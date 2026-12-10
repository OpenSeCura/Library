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
 * Functional units of the FPU (`FpuFU.v`).
 *
 * An FU is an in-order execution unit with a uniform interface (record `FU`):
 * - input `FUInK`: the decoded packet, the resolved rounding mode, the three raw operand
 *   registers and the integer operand -- everything `SpecFpu.execResOf` needs;
 * - output `FUOutK`: the destination register and the result (`FpuResK`);
 * - `fuAccepts pkt`: which packets the FU executes (used for routing at issue);
 * - `fuCanEnq` / `fuEnq` / `fuFirst` / `fuDeq` and internal rules `fuRules`.
 *
 * FUs built here, for the FPU's own format `F` (all execute exactly the spec's algorithm).
 * Every FU's result goes to an f register:
 * - `pipeFU`: the FMA pipe (`add`, `mul`, `fma`): `stagedPipe` running the multiplier of the
 *   pipe unit of `ImplFpuUnits.v`, then a register holding the aligned sum (`plMid`), which is
 *   normalised and rounded at write-back (`plPost`);
 * - `quickFU`: the quick f-result unit (`minmax`, `sgnj`, `cvtIF`, `round`, and the narrow
 *   conversions `cvtN` whose `nidx` names an entry of `narrow`), computed at enqueue into a
 *   1-entry output FIFO;
 * - `dsFU`: `stagedIter` running the divide / square-root unit (`div`, `sqrt`).
 * The staged units are wrapped with the metadata `{rd, wf}` (destination, "writes an f
 * register"), which travels with the operation (`withMeta*`).
 *
 * The operations whose result goes to an integer register (`cvtFI`, `cmp`, `fclass`) are not
 * executed by an FU: `intOutOfT` computes their result and flags combinationally, and the FPU
 * (`ImplFpu.v`) calls it from `intCompRule`, on the operation latched at issue.
 *
 * `fpuFUs` is the standard FU list.  See `Proof/FpuFUProof.v` for the correctness theorems.
 *)

From Stdlib Require Import String List ZArith Zmod Lia.
From Guru Require Import Primitives Library Syntax Combinators Notations Composition.
From Common Require Import IntMul ImplStaged.
From Common Require Import Util.
From Fpu Require Import FpCore ImplFpuUnits FpuArch SpecFpu.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope guru_scope.

Definition FUMetaK : Kind :=
  STRUCT_TYPE {
    "rd" :: Bit FprIdxSz ;
    "wf" :: Bool
  }.

(* A unit state with its metadata. *)
Definition WithMetaK (SK : Kind) : Kind :=
  STRUCT_TYPE {
    "meta" :: FUMetaK ;
    "st"   :: SK
  }.

Section FUs.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.

  Local Abbreviation PktK := (FpuPktK narrow).
  Local Abbreviation e := (fmtE F).
  Local Abbreviation f := (fmtF F).

  Definition FUInK : Kind :=
    STRUCT_TYPE {
      "pkt" :: PktK ;
      "rm"  :: Bit 3 ;
      "a"   :: Bit flen ;
      "b"   :: Bit flen ;
      "c"   :: Bit flen ;
      "x"   :: Bit xlen
    }.

  Definition FUOutK : Kind :=
    STRUCT_TYPE {
      "rd"  :: Bit FprIdxSz ;
      "res" :: FpuResK F xlen
    }.

  Record FU := mkFU {
    fuTree    : Tree Elem ;
    fuAccepts : forall ty, ty PktK -> Expr ty Bool ;
    fuCanEnq  : forall ty, Action ty fuTree Bool ;
    fuEnq     : forall ty, ty FUInK -> Action ty fuTree (Bit 0) ;
    fuFirst   : forall ty, Action ty fuTree (Option FUOutK) ;
    fuDeq     : forall ty, Action ty fuTree (Bit 0) ;
    fuRules   : forall ty, list (Action ty fuTree (Bit 0))
  }.

  Section Exprs.
    Variable ty : Kind -> Type.

    (* Operation family tests (routing). *)
    Definition isAddP    (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "add".
    Definition isMulP    (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "mul".
    Definition isFmaP    (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "fma".
    Definition isDivP    (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "div".
    Definition isSqrtP   (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "sqrt".
    Definition isMinmaxP (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "minmax".
    Definition isSgnjP   (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "sgnj".
    Definition isCvtIFP  (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "cvtIF".
    Definition isRoundP  (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "round".
    Definition isCvtNP   (pkt : ty PktK) : Expr ty Bool := (##pkt`"op") `? "cvtN".

    (* The narrow-conversion options of a packet. *)
    Definition cvtNOf (pkt : ty PktK) : Expr ty (CvtNOptK narrow) := (##pkt`"op") `! "cvtN".

    (* `nidx` names an entry of `narrow`. *)
    Definition nidxOk (pkt : ty PktK) : Expr ty Bool :=
      Or (map (fun k => Eq ((cvtNOf pkt) `"nidx") (cst (NIdxSz narrow) (Z.of_nat k))) (seq 0 (length narrow))).

    Definition fuMetaOf (inp : ty FUInK) : LetExpr ty FUMetaK :=
      LetE op : FpuOpK narrow <- ##inp`"pkt"`"op" ;
      RetE (STRUCT { "rd" ::= ##inp`"pkt"`"rd" ; "wf" ::= Not (opWritesXE narrow ty op) } : Expr ty FUMetaK).

    (* The request of an input to a unit. *)
    Definition reqOf (inp : ty FUInK) : LetExpr ty (FpReqK e f xlen) :=
      LetE pkt : PktK          <- ##inp`"pkt" ;
      LetE op  : FpuOpK narrow <- ##pkt`"op" ;
      LETE od  : FpOpDK        <- decodeOp narrow ty op ;
      LetE a   : Bit flen      <- ##inp`"a" ;
      LetE b   : Bit flen      <- ##inp`"b" ;
      LetE c   : Bit flen      <- ##inp`"c" ;
      RetE (STRUCT { "op" ::= #od ; "rm" ::= ##inp`"rm" ; "a" ::= #a ; "b" ::= #b ;
                     "c" ::= #c ; "x" ::= ##inp`"x" } : Expr ty (FpReqK e f xlen)).
  End Exprs.

  (* ---------------------------------------------------------------------------
   * Wrapping a staged unit with metadata
   * --------------------------------------------------------------------------- *)
  Section WithMeta.
    Variable SK OK : Kind.
    Variable initU   : forall ty, ty (FpReqK e f xlen) -> LetExpr ty SK.
    Variable stepU   : forall ty, ty SK -> LetExpr ty SK.
    Variable finishU : forall ty, ty SK -> LetExpr ty OK.
    (* How a unit output becomes a result (without `writesF`). *)
    Variable resU    : forall ty, ty OK -> Expr ty (FpResK e f xlen).

    Definition withMetaInit (ty : Kind -> Type) (inp : ty FUInK) : LetExpr ty (WithMetaK SK) :=
      LETE meta : FUMetaK      <- fuMetaOf ty inp ;
      LETE req : FpReqK e f xlen <- reqOf ty inp ;
      LETE st0 : SK              <- initU ty req ;
      RetE (STRUCT { "meta" ::= #meta ; "st" ::= #st0 } : Expr ty (WithMetaK SK)).

    Definition withMetaStep (ty : Kind -> Type) (s : ty (WithMetaK SK)) : LetExpr ty (WithMetaK SK) :=
      LetE cur : SK <- ##s`"st" ;
      LETE nxt : SK <- stepU ty cur ;
      RetE (STRUCT { "meta" ::= ##s`"meta" ; "st" ::= #nxt } : Expr ty (WithMetaK SK)).

    Definition withMetaFinish (ty : Kind -> Type) (s : ty (WithMetaK SK)) : LetExpr ty FUOutK :=
      LetE cur : SK               <- ##s`"st" ;
      LETE o   : OK               <- finishU ty cur ;
      LetE r   : FpResK e f xlen  <- resU ty o ;
      RetE (STRUCT {
        "rd"  ::= ##s`"meta"`"rd" ;
        "res" ::= STRUCT {
          "res"     ::= ##r`"res" ;
          "xres"    ::= ##r`"xres" ;
          "flags"   ::= ##r`"flags" ;
          "writesF" ::= ##s`"meta"`"wf" } } : Expr ty FUOutK).
  End WithMeta.

  (* ---------------------------------------------------------------------------
   * The fus
   * --------------------------------------------------------------------------- *)

  Definition resOut (ty : Kind -> Type) (o : ty (FpOutK e f)) : Expr ty (FpResK e f xlen) := fpRes e f xlen ty o.

  Section PipeFU.
    Variable mul_stages mul_bps : nat.
    Local Abbreviation SK := (PipeStateK e f (mul_stages * mul_bps)).
    Local Abbreviation SKM := (WithMetaK SK).
    (* What is registered between the two finish steps. *)
    Local Abbreviation MK := (WithMetaK (FmaMidK e f)).

    Definition plInit := withMetaInit SK (pipeInit e f xlen mul_stages mul_bps).
    Definition plStep := withMetaStep SK (pipeStep e f mul_stages mul_bps).
    Definition plFinish := withMetaFinish SK (FpOutK e f) (pipeFinish e f mul_stages mul_bps) resOut.

    (* The finish in two steps: `plMid` out of the last multiplier stage, `plPost` at write-back. *)
    Definition plMid (ty : Kind -> Type) (s : ty SKM) : LetExpr ty MK :=
      LetE cur : SK            <- ##s`"st" ;
      LETE mid : FmaMidK e f   <- pipeMid e f mul_stages mul_bps ty cur ;
      RetE (STRUCT { "meta" ::= ##s`"meta" ; "st" ::= #mid } : Expr ty MK).
    Definition plPost := withMetaFinish (FmaMidK e f) (FpOutK e f) (pipePost e f) resOut.

    (* The multiplier pipeline, then the register between the two finish steps. *)
    Definition pipeTree : Tree Elem :=
      Node "fma" [ stagedPipeTree SKM mul_stages ; fifoTree 1 MK ].

    (* Out of the last multiplier stage: alignment and addition, into the register. *)
    Definition pipeXfer (ty : Kind -> Type) : Action ty pipeTree (Bit 0) :=
      LetA h    : Option MK <- liftAction child0Path (stagedPipeFirst SKM MK mul_stages plMid ty) ;
      LetA full : Bool      <- liftAction child1Path (@isFull 1 MK ty) ;
      If (And [ #h`"valid" ; Not #full ]) Then (
        Let m : MK <- #h`"data" ;
        LetA _ : Bit 0 <- liftAction child1Path (@enq 1 MK ty m) ;
        liftAction child0Path (stagedPipeDeq SKM mul_stages ty)
      ) Else Retv ;
      Retv.

    Definition pipeFirst (ty : Kind -> Type) : Action ty pipeTree (Option FUOutK) :=
      LetA o : Option MK <- liftAction child1Path (@first 1 MK ty) ;
      Let m  : MK        <- #o`"data" ;
      LetL r : FUOutK    <- plPost ty m ;
      Return (STRUCT { "data" ::= #r ; "valid" ::= #o`"valid" } : Expr ty (Option FUOutK)).

    Definition pipeFU : FU := {|
      fuTree    := pipeTree ;
      fuAccepts := fun ty pkt => Or [ isAddP ty pkt ; isMulP ty pkt ; isFmaP ty pkt ] ;
      fuCanEnq  := fun ty => liftAction child0Path (stagedPipeCanEnq SKM mul_stages ty) ;
      fuEnq     := fun ty inp => liftAction child0Path (@stagedPipeEnq FUInK SKM mul_stages plInit ty inp) ;
      fuFirst   := pipeFirst ;
      fuDeq     := fun ty => liftAction child1Path (@deq 1 MK ty) ;
      fuRules   := fun ty =>
        (map (fun r => liftAction child0Path r) (stagedPipeAllStageRules SKM mul_stages plStep ty)
         ++ [ pipeXfer ty ])%list
    |}.
  End PipeFU.

  (* Divide and square root: one iterative unit on shared registers. *)
  Section DsFU.
    Local Abbreviation SK := (DsStateK e f).
    Local Abbreviation n := (divSteps f).

    Definition dsSteps (ty : Kind -> Type) (_ : ty FUInK) : LetExpr ty (Bit (iterStepsSz n)) :=
      RetE (Const ty (Bit (iterStepsSz n)) (bits.of_Z (iterStepsSz n) (Z.of_nat n))).
    Definition dsInitL := withMetaInit SK (dsInit e f xlen).
    Definition dsStepL := withMetaStep SK (dsStep e f).
    Definition dsFinishL := withMetaFinish SK (FpOutK e f) (dsFinish e f) resOut.

    Definition dsFU : FU := {|
      fuTree    := stagedIterTree (WithMetaK SK) n ;
      fuAccepts := fun ty pkt => Or [ isDivP ty pkt ; isSqrtP ty pkt ] ;
      fuCanEnq  := fun ty => stagedIterCanEnq (WithMetaK SK) n ty ;
      fuEnq     := fun ty inp => @stagedIterEnq FUInK (WithMetaK SK) n dsSteps dsInitL ty inp ;
      fuFirst   := fun ty => stagedIterFirst (WithMetaK SK) FUOutK n dsFinishL ty ;
      fuDeq     := fun ty => stagedIterDeq (WithMetaK SK) n ty ;
      fuRules   := fun ty => [ stagedIterStep (WithMetaK SK) n dsStepL ty ]
    |}.
  End DsFU.

  (* The narrow conversions, sharing what is common to the formats.
   * - Narrow to own: each format unpacks its operand and extends it to the own format's widths
   *   by wiring (`cvtFromPre`); the selected one is rebiased by one adder (`cvtWideFin`) and
   *   rounded by one `cvtPost`.  This needs every narrow format to be no wider than the own.
   * - Own to narrow: the operand is unpacked once; each format rounds it to its own width
   *   (`cvtToOut`). *)
  Definition NarrowOutK : Kind := STRUCT_TYPE { "res" :: Bit flen ; "flags" :: Bit 5 }.
  Definition CvtSelK : Kind := STRUCT_TYPE { "p" :: CvtWideK e f ; "n" :: NarrowOutK }.

  Section CvtFU.
    Variable ty : Kind -> Type.

    Definition cvtFromPre (G : FpFmt) (a : ty (Bit flen)) : LetExpr ty (CvtWideK e f) :=
      LetE ag : Bit (fmtW G)                 <- fpUnbox F ty G a ;
      LETE ug : FpUnpK (fmtE G) (fmtF G)     <- fpUnpack true (fmtE G) (fmtF G) ty ag ;
      cvtWiden true (fmtE G) (fmtF G) e f ty ug.

    (* A narrow result, boxed into a register. *)
    Definition boxOut (G : FpFmt) (o : ty (FpOutK (fmtE G) (fmtF G))) : LetExpr ty NarrowOutK :=
      LetE r : Bit (fmtW G) <- ##o`"res" ;
      RetE (STRUCT { "res" ::= fpBox F ty G (#r) ; "flags" ::= ##o`"flags" } : Expr ty NarrowOutK).

    Definition cvtToOut (G : FpFmt) (rm : ty (Bit 3)) (ua : ty (FpUnpK e f)) : LetExpr ty NarrowOutK :=
      LETE p : CvtPreK (fmtE G) (fmtF G) <- cvtPre true e f (fmtE G) (fmtF G) ty ua ;
      LETE o : FpOutK (fmtE G) (fmtF G)  <- cvtPost true (fmtE G) (fmtF G) ty rm p ;
      boxOut G o.

    (* Select the narrow format `nidx` (entries from position `k` on). *)
    Fixpoint cvtSel (rm : ty (Bit 3)) (a : ty (Bit flen)) (ua : ty (FpUnpK e f)) (nidx : ty (Bit (NIdxSz narrow)))
      (gs : list FpFmt) (k : nat) (acc : ty CvtSelK) : LetExpr ty CvtSelK :=
      match gs with
      | nil => RetE (#acc)
      | G :: rest =>
          LETE p    : CvtWideK e f <- cvtFromPre G a ;
          LETE n    : NarrowOutK  <- cvtToOut G rm ua ;
          LetE acc' : CvtSelK     <- ITE (Eq (#nidx) (cst (NIdxSz narrow) (Z.of_nat k)))
                                         (STRUCT { "p" ::= #p ; "n" ::= #n } : Expr ty CvtSelK) (#acc) ;
          cvtSel rm a ua nidx rest (S k) acc'
      end.

    (* The result from the selected format's values: round to the own format, or take the
     * narrow result. *)
    Definition cvtFinE (toN : ty Bool) (oF : ty (FpOutK e f)) (n : ty NarrowOutK) : Expr ty (FpuResK F xlen) :=
      STRUCT {
        "res"     ::= ITE (#toN) (##n`"res") (##oF`"res") ;
        "xres"    ::= @cst ty xlen 0 ;
        "flags"   ::= ITE (#toN) (##n`"flags") (##oF`"flags") ;
        "writesF" ::= Const ty Bool true
      }.

    Definition cvtFin (toN : ty Bool) (rm : ty (Bit 3)) (sel : ty CvtSelK) : LetExpr ty (FpuResK F xlen) :=
      LetE w  : CvtWideK e f <- ##sel`"p" ;
      LetE n  : NarrowOutK   <- ##sel`"n" ;
      LETE p  : CvtPreK e f  <- cvtWideFin e f ty w ;
      LETE oF : FpOutK e f   <- cvtPost true e f ty rm p ;
      RetE (cvtFinE toN oF n).

    Definition cvtOut (inp : ty FUInK) : LetExpr ty FUOutK :=
      LetE pkt  : PktK                <- ##inp`"pkt" ;
      LetE op   : FpuOpK narrow       <- ##pkt`"op" ;
      LetE pN   : CvtNOptK narrow     <- #op `! "cvtN" ;
      LetE toN  : Bool                <- ##pN`"toNarrow" ;
      LetE nidx : Bit (NIdxSz narrow) <- ##pN`"nidx" ;
      LetE rm   : Bit 3               <- ##inp`"rm" ;
      LetE a    : Bit flen            <- ##inp`"a" ;
      LETE ua   : FpUnpK e f          <- fpUnpack true e f ty a ;
      LetE s0   : CvtSelK             <- Const ty CvtSelK (getDefault CvtSelK) ;
      LETE sel  : CvtSelK             <- cvtSel rm a ua nidx narrow 0 s0 ;
      LETE r    : FpuResK F xlen      <- cvtFin toN rm sel ;
      RetE (STRUCT { "rd" ::= ##pkt`"rd" ; "res" ::= #r } : Expr ty FUOutK).
  End CvtFU.

  (* The quick f-result unit: a narrow conversion, or a quick op in the own format. *)
  Section QuickFU.
    Variable ty : Kind -> Type.

    Definition quickOut (inp : ty FUInK) : LetExpr ty FUOutK :=
      LetE pkt : PktK            <- ##inp`"pkt" ;
      LETE n   : FUOutK          <- cvtOut ty inp ;
      LETE req : FpReqK e f xlen <- reqOf ty inp ;
      LETE q   : FpOutK e f      <- quickFSpec true e f xlen wlen ty req ;
      LetE m   : FUOutK          <- STRUCT {
        "rd"  ::= ##pkt`"rd" ;
        "res" ::= STRUCT { "res" ::= ##q`"res" ; "xres" ::= @cst ty xlen 0 ;
                           "flags" ::= ##q`"flags" ; "writesF" ::= Const ty Bool true } } ;
      RetE (ITE (isCvtNP ty pkt) (#n) (#m)).
  End QuickFU.

  Definition quickFU : FU := {|
    fuTree    := fifoTree 1 FUOutK ;
    fuAccepts := fun ty pkt =>
      Or [ isMinmaxP ty pkt ; isSgnjP ty pkt ; isCvtIFP ty pkt ; isRoundP ty pkt ;
           And [ isCvtNP ty pkt ; nidxOk ty pkt ] ] ;
    fuCanEnq  := fun ty => (LetA full : Bool <- @isFull 1 FUOutK ty ; Return (Not #full)) ;
    fuEnq     := fun ty inp => (LetL o : FUOutK <- quickOut ty inp ; @enq 1 FUOutK ty o) ;
    fuFirst   := fun ty => @first 1 FUOutK ty ;
    fuDeq     := fun ty => @deq 1 FUOutK ty ;
    fuRules   := fun ty => []
  |}.

  (* The result and flags of an operation whose result goes to an integer register, from what
   * such an operation reads: operation, rounding mode, two operands.  The conversion is the
   * one-shifter `fpToIntH` of `ImplFpuUnits.v`.  (`Proof/FpuFUProof.v` relates it to the core's
   * `toIntSpec` through `intOutOf`.) *)
  Definition intOutOfT (ty : Kind -> Type) (op : ty (FpuOpK narrow)) (rm : ty (Bit 3)) (a b : ty (Bit flen))
    : LetExpr ty (IntOutK xlen) :=
    LETE od : FpOpDK         <- decodeOp narrow ty op ;
    LETE ua : FpUnpK e f     <- fpUnpack true e f ty a ;
    LETE ub : FpUnpK e f     <- fpUnpack true e f ty b ;
    toIntCoreH e f xlen wlen ty od rm a b ua ub.

  (* The standard FUs: the FMA pipe (multiplier with `mul_stages` stages of `mul_bps` bits), the
   * quick f-result unit, the divide / square-root unit. *)
  Definition fpuFUs (mul_stages mul_bps : nat) : list FU :=
    [ pipeFU mul_stages mul_bps ; quickFU ; dsFU ].
End FUs.
