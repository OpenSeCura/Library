(*
 * Copyright 2026 Google LLC
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

(*
 * Pipelined FPU (`ImplFpu.v`).
 *
 * State (`implTree ls`): the architectural state `fpuArchTree` of `FpuArch.v`, a control block
 * `ctl` = { `pend` : one bit per f register with an FP operation in flight, `lpend` : one bit
 * per f register reserved by a load, `int` : the latched integer-result operation and the queue
 * `intq` of integer results not yet collected },
 * and the execution fus `ls` (`FpuFU.v`).
 *
 * Scoreboard: an f register is busy if its `pend` or `lpend` bit is set.  Only RAW and WAW are
 * blocked: the sources the operation reads (`usesRs1E` / `usesRs2E` / `usesRs3E` of `SpecFpu.v`)
 * and its f destination must not be busy.  A source the operation does not read is not
 * checked; its register value is passed on, and the fu ignores it.  There is no WAR stall, since
 * operands are read at issue.  Results are written back out of order, as soon as a fu produces them.
 *
 * Integer results (`cvtFI`, `cmp`, `fclass`) take two steps, so that no arithmetic is on the
 * issue path.  Issue latches what the operation reads (`IntStK`: destination, operation,
 * rounding mode, two operands) in a one-entry register.  The rule `intCompRule` then computes
 * the result, ORs its flags into `fflags`, and moves `{rd, xres}` into `intq`, where it waits
 * until the parent collects it.  `intq` is a FIFO (`ShiftFifo.v`) with `nint` entries: it
 * returns results in issue order, and a result can be collected as soon as it is the oldest.
 *
 * Interface (every call has a ready flag; a call that is not ready changes nothing):
 * - `fpuIssue pkt x` : Bool -- issue one decoded instruction.  Ready iff the sources it reads
 *   are not busy, and: for an f result, rd is not busy and the first fu that accepts the packet can
 *   accept; for an integer result, the latch is free.  Sets `fs` to Dirty.
 * - `fpuIntResp` : Option {rd, xres} -- the oldest integer result and its destination.
 * - `fpuReserve rd` : Bool / `fpuFill rd v` : Bool -- an FP load: reserve the destination at
 *   issue (sets `fs` to Dirty), write the loaded value later.
 * - `fpuCancel rd` : Bool -- give up a reserved load that will not complete (it faulted): the
 *   reservation is dropped and the register keeps its value; `fs` stays Dirty.
 * - `fpuReadT idx` : Option (Bit flen) / `fpuWriteT idx v` : Bool -- raw access (moves, stores);
 *   ready iff `idx` is not busy.
 * - `frmRead`, `frmWrite`, `fsRead`, `fsWrite` -- always ready.
 * - `fflagsReadT`, `fcsrReadT`, `fflagsWriteT`, `fcsrWriteT` -- ready iff no f-result operation
 *   is in flight (`pend = 0`) and no integer-result operation is latched: then every flag of an
 *   accepted operation is in `fflags`.
 * Internal rules: `intCompRule`, each fu's own rules, and one write-back rule per fu.
 *
 * A parent calls the interface actions from its own rules and adds `fpuImplRules` to its rule
 * list.  What it may assume about them is the interface contract of `Proof/FpuContract.v`.
 *)

From Stdlib Require Import String List ZArith Zmod Lia.
From Guru Require Import Primitives Library Syntax Combinators Notations Composition.
From Common Require Import ImplStaged.
From Common Require Import Util.
From Fpu Require Import FpCore FpuArch SpecFpu FpuFU.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope guru_scope.

(* ---------------------------------------------------------------------------
 * One-bit-per-register vectors
 * --------------------------------------------------------------------------- *)

Definition RegVecSz : Z := 2 ^ FprIdxSz.

Section BitVec.
  Variable ty : Kind -> Type.

  Definition bitMaskE (i : Expr ty (Bit FprIdxSz)) : Expr ty (Bit RegVecSz) := Sll (cst RegVecSz 1) i.
  Definition bitTestE (w : Expr ty (Bit RegVecSz)) (i : Expr ty (Bit FprIdxSz)) : Expr ty Bool :=
    Not (Eq (And [ w ; bitMaskE i ]) (cst RegVecSz 0)).
  Definition bitSetE (w : Expr ty (Bit RegVecSz)) (i : Expr ty (Bit FprIdxSz)) : Expr ty (Bit RegVecSz) :=
    Or [ w ; bitMaskE i ].
  Definition bitClrE (w : Expr ty (Bit RegVecSz)) (i : Expr ty (Bit FprIdxSz)) : Expr ty (Bit RegVecSz) :=
    And [ w ; Not (bitMaskE i) ].
End BitVec.

(* Bit `r` of `w`. *)
Definition bitOf (w : bits RegVecSz) (r : bits FprIdxSz) : bool := Z.testbit (Zmod.unsigned w) (Zmod.unsigned r).

(* ---------------------------------------------------------------------------
 * Control block
 * --------------------------------------------------------------------------- *)

(* An integer result waiting to be collected: destination and value. *)
Definition IntEntK (xlen : Z) : Kind :=
  STRUCT_TYPE {
    "rd"   :: Bit FprIdxSz ;
    "xres" :: Bit xlen
  }.

(* An integer-result operation latched at issue, before it is computed: destination, operation,
 * resolved rounding mode, and the two operands such an operation reads. *)
Definition IntStK (flen : Z) (narrow : list FpFmt) : Kind :=
  STRUCT_TYPE {
    "rd" :: Bit FprIdxSz ;
    "op" :: FpuOpK narrow ;
    "rm" :: Bit 3 ;
    "a"  :: Bit flen ;
    "b"  :: Bit flen
  }.

Section Ctl.
  (* The kind of a latched integer-result operation. *)
  Variable SK : Kind.
  Variable xlen : Z.
  (* `intq` has `nint` entries.  Use at least 1: with none, a latched integer-result operation
   * is never computed (`fpu_contract_ref` requires `1 <= nint`). *)
  Variable nint : nat.

  Local Abbreviation QK := (IntEntK xlen).

  Definition intqTree : Tree Elem := fifoTree nint QK.
  Definition stageTree : Tree Elem := fifoTree 1 SK.
  (* The integer-result block: the queue of results, and the one latched operation. *)
  Definition intTree : Tree Elem := Node "int" [ intqTree ; stageTree ].

  Definition ctlTree : Tree Elem :=
    Node "ctl" [
      Leaf "pend"    (EReg (Build_Reg (Bit RegVecSz) (Some (getDefault _)))) ;
      Leaf "lpend"   (EReg (Build_Reg (Bit RegVecSz) (Some (getDefault _)))) ;
      intTree
    ].

  Variable ty : Kind -> Type.
  Definition ctlReadPend : Action ty ctlTree (Bit RegVecSz) := RegRead v <- "ctl.pend" in ctlTree ; Return (#v).
  Definition ctlWritePend (v : Expr ty (Bit RegVecSz)) : Action ty ctlTree (Bit 0) := RegWrite "ctl.pend" in ctlTree <- v ; Retv.
  Definition ctlReadLpend : Action ty ctlTree (Bit RegVecSz) := RegRead v <- "ctl.lpend" in ctlTree ; Return (#v).
  Definition ctlWriteLpend (v : Expr ty (Bit RegVecSz)) : Action ty ctlTree (Bit 0) := RegWrite "ctl.lpend" in ctlTree <- v ; Retv.

  Definition liftInt {k} (a : Action ty intTree k) : Action ty ctlTree k := liftAction child2Path a.
  Definition liftIntq {k} (a : Action ty intqTree k) : Action ty ctlTree k := liftInt (liftAction child0Path a).
  Definition liftStage {k} (a : Action ty stageTree k) : Action ty ctlTree k := liftInt (liftAction child1Path a).

  Definition intqCanEnq : Action ty ctlTree Bool :=
    liftIntq (LetA full : Bool <- @isFull nint QK ty ; Return (Not #full)).
  Definition intqEnq (v : ty QK) : Action ty ctlTree (Bit 0) := liftIntq (@enq nint QK ty v).
  Definition intqFirst : Action ty ctlTree (Option QK) := liftIntq (@first nint QK ty).
  Definition intqDeq : Action ty ctlTree (Bit 0) := liftIntq (@deq nint QK ty).

  Definition stageCanEnq : Action ty ctlTree Bool :=
    liftStage (LetA full : Bool <- @isFull 1 SK ty ; Return (Not #full)).
  Definition stageEmpty : Action ty ctlTree Bool := liftStage (@isEmpty 1 SK ty).
  Definition stageEnq (v : ty SK) : Action ty ctlTree (Bit 0) := liftStage (@enq 1 SK ty v).
  Definition stageFirst : Action ty ctlTree (Option SK) := liftStage (@first 1 SK ty).
  Definition stageDeq : Action ty ctlTree (Bit 0) := liftStage (@deq 1 SK ty).
End Ctl.

Section ImplFpu.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Variable nint : nat.

  Local Abbreviation FU := (FU F xlen narrow).
  Local Abbreviation FUInK := (FUInK F xlen narrow).
  Local Abbreviation PktK := (FpuPktK narrow).
  Local Abbreviation FUOutK := (FUOutK F xlen).
  Local Abbreviation ResK := (FpuResK F xlen).
  Local Abbreviation ISK := (IntStK flen narrow).

  Fixpoint fusTree (ls : list FU) : Tree Elem :=
    match ls with
    | nil => Node "fus" []
    | L :: rest => Node "fus" [ fuTree _ _ _ L ; fusTree rest ]
    end.

  Definition implTree (ls : list FU) : Tree Elem :=
    Node "fpu" [ fpuArchTree flen ; ctlTree ISK xlen nint ; fusTree ls ].

  (* --- FU-list actions --- *)
  Section FUActions.
    Variable ty : Kind -> Type.

    (* Enqueue `inp` into the first fu accepting `pkt`, if `go` and that fu can accept.
     * Returns whether it was enqueued. *)
    Fixpoint tryEnqFUs (ls : list FU) (go : ty Bool) (pkt : ty PktK) (inp : ty FUInK)
      : Action ty (fusTree ls) Bool :=
      match ls return Action ty (fusTree ls) Bool with
      | nil => Return (Const ty Bool false)
      | L :: rest =>
          LetIf r : Bool <- If (fuAccepts _ _ _ L ty pkt) Then (
            LetA ce : Bool <- liftAction child0Path (fuCanEnq _ _ _ L ty) ;
            Let ok : Bool <- And [ #go ; #ce ] ;
            If #ok Then (liftAction child0Path (fuEnq _ _ _ L ty inp)) Else Retv ;
            Return #ok
          ) Else (
            liftAction child1Path (tryEnqFUs rest go pkt inp)
          ) ;
          Return #r
      end.

    (* Rules of every fu, given how to lift a fu action to the top tree and the write-back
     * rule of a fu. *)
    Fixpoint fusRules (Ttop : Tree Elem)
      (wb : forall L : FU, (forall k, Action ty (fuTree _ _ _ L) k -> Action ty Ttop k) -> Action ty Ttop (Bit 0))
      (ls : list FU) : (forall k, Action ty (fusTree ls) k -> Action ty Ttop k) -> list (Action ty Ttop (Bit 0)) :=
      match ls return (forall k, Action ty (fusTree ls) k -> Action ty Ttop k) -> list (Action ty Ttop (Bit 0)) with
      | nil => fun _ => []
      | L :: rest => fun lf =>
          wb L (fun k a => lf k (liftAction child0Path a))
          :: map (fun r => lf _ (liftAction child0Path r)) (fuRules _ _ _ L ty)
          ++ fusRules Ttop wb rest (fun k a => lf k (liftAction child1Path a))
      end.
  End FUActions.

  Variable ls : list FU.
  Local Abbreviation IT := (implTree ls).

  Section Actions.
    Variable ty : Kind -> Type.

    Definition liftArch {k} (a : Action ty (fpuArchTree flen) k) : Action ty IT k := liftAction child0Path a.
    Definition liftCtl {k} (a : Action ty (ctlTree ISK xlen nint) k) : Action ty IT k := liftAction child1Path a.
    Definition liftFUs {k} (a : Action ty (fusTree ls) k) : Action ty IT k := liftAction child2Path a.

    Definition busyE (pend lpend : ty (Bit RegVecSz)) (r : Expr ty (Bit FprIdxSz)) : Expr ty Bool :=
      Or [ bitTestE ty (#pend) r ; bitTestE ty (#lpend) r ].

    (* The scoreboard allows issuing `pkt` (`wf`: it writes an f register): the sources it
     * reads and its f destination are not busy. *)
    Definition sbOkE (pend lpend : ty (Bit RegVecSz)) (pkt : ty PktK) (wf : ty Bool) : Expr ty Bool :=
      And [ ITE (usesRs1E narrow ty (##pkt`"op")) (Not (busyE pend lpend (##pkt`"rs1"))) (Const ty Bool true) ;
            ITE (usesRs2E narrow ty (##pkt`"op")) (Not (busyE pend lpend (##pkt`"rs2"))) (Const ty Bool true) ;
            ITE (usesRs3E narrow ty (##pkt`"op")) (Not (busyE pend lpend (##pkt`"rs3"))) (Const ty Bool true) ;
            ITE (#wf) (Not (busyE pend lpend (##pkt`"rd"))) (Const ty Bool true) ].

    Definition fpuIssue (pkt : ty PktK) (x : ty (Bit xlen)) : Action ty IT Bool :=
      LetA pend  : Bit RegVecSz <- liftCtl (ctlReadPend ISK xlen nint ty) ;
      LetA lpend : Bit RegVecSz <- liftCtl (ctlReadLpend ISK xlen nint ty) ;
      LetA frm   : Bit 3        <- liftArch (archReadFrm flen ty) ;
      LetA a     : Bit flen     <- liftArch (archReadFpr flen ty (##pkt`"rs1")) ;
      LetA b     : Bit flen     <- liftArch (archReadFpr flen ty (##pkt`"rs2")) ;
      LetA c     : Bit flen     <- liftArch (archReadFpr flen ty (##pkt`"rs3")) ;
      Let op     : FpuOpK narrow <- ##pkt`"op" ;
      Let wf     : Bool         <- Not (opWritesXE narrow ty op) ;
      Let sbOk   : Bool         <- sbOkE pend lpend pkt wf ;
      Let inp    : FUInK      <- STRUCT { "pkt" ::= #pkt ; "rm" ::= resolveRm ty (##pkt`"rm") (#frm) ;
                                            "a" ::= #a ; "b" ::= #b ; "c" ::= #c ; "x" ::= #x } ;
      (* An f result: into the first fu that accepts it. *)
      Let goF    : Bool         <- And [ #sbOk ; #wf ] ;
      LetA okF   : Bool         <- liftFUs (tryEnqFUs ty ls goF pkt inp) ;
      (* An integer result: latch what the operation reads; `intCompRule` computes it. *)
      LetA ce    : Bool         <- liftCtl (stageCanEnq ISK xlen nint ty) ;
      Let okI    : Bool         <- And [ #sbOk ; Not (#wf) ; #ce ] ;
      Let st     : ISK          <- STRUCT { "rd" ::= ##pkt`"rd" ; "op" ::= #op ;
                                            "rm" ::= resolveRm ty (##pkt`"rm") (#frm) ;
                                            "a" ::= #a ; "b" ::= #b } ;
      If #okF Then (liftCtl (ctlWritePend ISK xlen nint ty (bitSetE ty (#pend) (##pkt`"rd")))) Else Retv ;
      If #okI Then (liftCtl (stageEnq ISK xlen nint ty st)) Else Retv ;
      Let ok     : Bool         <- Or [ #okF ; #okI ] ;
      If #ok Then (liftArch (archWriteFs flen ty (cst 2 FsDirty))) Else Retv ;
      Return #ok.

    Definition fpuIntResp : Action ty IT (Option (IntEntK xlen)) :=
      LetA o : Option (IntEntK xlen) <- liftCtl (intqFirst ISK xlen nint ty) ;
      If (#o`"valid") Then (liftCtl (intqDeq ISK xlen nint ty)) Else Retv ;
      Return (#o).

    Definition fpuReserve (rd : ty (Bit FprIdxSz)) : Action ty IT Bool :=
      LetA pend  : Bit RegVecSz <- liftCtl (ctlReadPend ISK xlen nint ty) ;
      LetA lpend : Bit RegVecSz <- liftCtl (ctlReadLpend ISK xlen nint ty) ;
      Let ok : Bool <- Not (busyE pend lpend (#rd)) ;
      If #ok Then (
        Act (liftCtl (ctlWriteLpend ISK xlen nint ty (bitSetE ty (#lpend) (#rd)))) ;
        liftArch (archWriteFs flen ty (cst 2 FsDirty))
      ) Else Retv ;
      Return #ok.

    Definition fpuFill (rd : ty (Bit FprIdxSz)) (v : ty (Bit flen)) : Action ty IT Bool :=
      LetA lpend : Bit RegVecSz <- liftCtl (ctlReadLpend ISK xlen nint ty) ;
      Let ok : Bool <- bitTestE ty (#lpend) (#rd) ;
      If #ok Then (
        Act (liftArch (archWriteFpr flen ty (#rd) (#v))) ;
        liftCtl (ctlWriteLpend ISK xlen nint ty (bitClrE ty (#lpend) (#rd)))
      ) Else Retv ;
      Return #ok.

    (* Give up a reserved load (one that will not complete): the register keeps its value. *)
    Definition fpuCancel (rd : ty (Bit FprIdxSz)) : Action ty IT Bool :=
      LetA lpend : Bit RegVecSz <- liftCtl (ctlReadLpend ISK xlen nint ty) ;
      Let ok : Bool <- bitTestE ty (#lpend) (#rd) ;
      If #ok Then (liftCtl (ctlWriteLpend ISK xlen nint ty (bitClrE ty (#lpend) (#rd)))) Else Retv ;
      Return #ok.

    Definition fpuReadT (idx : ty (Bit FprIdxSz)) : Action ty IT (Option (Bit flen)) :=
      LetA pend  : Bit RegVecSz <- liftCtl (ctlReadPend ISK xlen nint ty) ;
      LetA lpend : Bit RegVecSz <- liftCtl (ctlReadLpend ISK xlen nint ty) ;
      LetA v     : Bit flen     <- liftArch (fpuRead F ty (#idx)) ;
      Return (STRUCT { "data" ::= #v ; "valid" ::= Not (busyE pend lpend (#idx)) } : Expr ty (Option (Bit flen))).

    Definition fpuWriteT (idx : ty (Bit FprIdxSz)) (v : ty (Bit flen)) : Action ty IT Bool :=
      LetA pend  : Bit RegVecSz <- liftCtl (ctlReadPend ISK xlen nint ty) ;
      LetA lpend : Bit RegVecSz <- liftCtl (ctlReadLpend ISK xlen nint ty) ;
      Let ok : Bool <- Not (busyE pend lpend (#idx)) ;
      If #ok Then (liftArch (fpuWrite F ty (#idx) (#v))) Else Retv ;
      Return #ok.

    (* No f-result operation in flight, and no integer-result operation latched: every flag
     * of an accepted operation is in `fflags`. *)
    Definition drainedE (pend : ty (Bit RegVecSz)) : Expr ty Bool := Eq (#pend) (cst RegVecSz 0).

    Definition fpuDrained : Action ty IT Bool :=
      LetA pend : Bit RegVecSz <- liftCtl (ctlReadPend ISK xlen nint ty) ;
      LetA se   : Bool         <- liftCtl (stageEmpty ISK xlen nint ty) ;
      Return (And [ drainedE pend ; #se ]).

    Definition fpuFflagsReadT : Action ty IT (Option (Bit 5)) :=
      LetA ok : Bool  <- fpuDrained ;
      LetA v  : Bit 5 <- liftArch (fflagsRead F ty) ;
      Return (STRUCT { "data" ::= #v ; "valid" ::= #ok } : Expr ty (Option (Bit 5))).

    Definition fpuFcsrReadT : Action ty IT (Option (Bit 8)) :=
      LetA ok : Bool  <- fpuDrained ;
      LetA v  : Bit 8 <- liftArch (fcsrRead F ty) ;
      Return (STRUCT { "data" ::= #v ; "valid" ::= #ok } : Expr ty (Option (Bit 8))).

    Definition fpuFflagsWriteT (v : ty (Bit 5)) : Action ty IT Bool :=
      LetA ok : Bool <- fpuDrained ;
      If #ok Then (liftArch (fflagsWrite F ty (#v))) Else Retv ;
      Return #ok.

    Definition fpuFcsrWriteT (v : ty (Bit 8)) : Action ty IT Bool :=
      LetA ok : Bool <- fpuDrained ;
      If #ok Then (liftArch (fcsrWrite F ty (#v))) Else Retv ;
      Return #ok.

    Definition fpuFrmRead : Action ty IT (Bit 3) := liftArch (frmRead F ty).
    Definition fpuFrmWrite (v : ty (Bit 3)) : Action ty IT (Bit 0) := liftArch (frmWrite F ty (#v)).
    Definition fpuFsRead : Action ty IT (Bit 2) := liftArch (fsRead F ty).
    Definition fpuFsWrite (v : ty (Bit 2)) : Action ty IT (Bit 0) := liftArch (fsWrite F ty (#v)).

    (* Write-back of a finished f result from a fu. *)
    Definition wbRule (L : FU) (lf : forall k, Action ty (fuTree _ _ _ L) k -> Action ty IT k)
      : Action ty IT (Bit 0) :=
      LetA o : Option FUOutK <- lf _ (fuFirst _ _ _ L ty) ;
      If (And [ #o`"valid" ; #o`"data"`"res"`"writesF" ]) Then (
        Act (liftArch (archWriteFpr flen ty (#o`"data"`"rd") (#o`"data"`"res"`"res"))) ;
        LetA ff   : Bit 5        <- liftArch (archReadFflags flen ty) ;
        Act (liftArch (archWriteFflags flen ty (Or [ #ff ; #o`"data"`"res"`"flags" ]))) ;
        LetA pend : Bit RegVecSz <- liftCtl (ctlReadPend ISK xlen nint ty) ;
        Act (liftCtl (ctlWritePend ISK xlen nint ty (bitClrE ty (#pend) (#o`"data"`"rd")))) ;
        lf _ (fuDeq _ _ _ L ty)
      ) Else Retv ;
      Retv.

    (* Compute the latched integer-result operation: its result goes into `intq`, its flags
     * into `fflags`. *)
    Definition intCompRule : Action ty IT (Bit 0) :=
      LetA o  : Option ISK <- liftCtl (stageFirst ISK xlen nint ty) ;
      LetA ce : Bool       <- liftCtl (intqCanEnq ISK xlen nint ty) ;
      If (And [ #o`"valid" ; #ce ]) Then (
        Let op  : FpuOpK narrow <- #o`"data"`"op" ;
        Let rm  : Bit 3         <- #o`"data"`"rm" ;
        Let a   : Bit flen      <- #o`"data"`"a" ;
        Let b   : Bit flen      <- #o`"data"`"b" ;
        LetL ir : IntOutK xlen  <- intOutOfT F xlen wlen narrow ty op rm a b ;
        Let ent : IntEntK xlen  <- STRUCT { "rd" ::= #o`"data"`"rd" ; "xres" ::= ##ir`"xres" } ;
        Act (liftCtl (intqEnq ISK xlen nint ty ent)) ;
        LetA ff : Bit 5 <- liftArch (archReadFflags flen ty) ;
        Act (liftArch (archWriteFflags flen ty (Or [ #ff ; ##ir`"flags" ]))) ;
        liftCtl (stageDeq ISK xlen nint ty)
      ) Else Retv ;
      Retv.

    Definition fpuImplRules : list (Action ty IT (Bit 0)) :=
      intCompRule :: fusRules ty IT wbRule ls (fun k a => liftFUs a).
  End Actions.
End ImplFpu.
