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
 * Staged FPU execution units (`ImplFpuUnits.v`), one format `(e, f)`.
 *
 * Each unit runs the algorithm of `FpCore.v` as `finish (step^n (init req))` on a generic
 * controller of `ImplStaged.v`:
 *
 * - Pipe unit, the FMA pipe (`stagedPipe`, `mul_stages` stages): ADD / SUB, MUL and FMA only
 *   (`FpCore.fmaSpec`).  `init` = `fmaInfoOf` + operands of the significand product, each
 *   stage = `mul_bps` bits of the unsigned shift-and-add multiplier (`IntMul.v`), `finish` =
 *   `fmaFinishCore`, which the unit does in two registered steps (`pipeMid`: alignment and
 *   addition; `pipePost`: normalisation and rounding).  The multiplier width `mul_stages * mul_bps` must be at least `p = f + 1`
 *   (the significands are zero-extended), so any number of stages works for any format.
 * - Divide unit (`stagedIter`, `f + 3` iterations): restoring division of the significands,
 *   one quotient bit per iteration; `finish` = `divFinishCore` (spec: `Div` / `Rem`).
 * - Square-root unit (`stagedIter`, `f + 3` iterations): `sqrtInit` / `sqrtStep` / `sqrtFinish`
 *   of `FpCore.v`.
 *
 * See `Proof/FpuUnitsProof.v`.
 *)

From Stdlib Require Import String List ZArith Zmod Lia.
From Guru Require Import Primitives Library Syntax Combinators Notations.
From Common Require Import IntMul ImplStaged.
From Common Require Import Util.
From Fpu Require Import FpCore.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope guru_scope.

(* ===========================================================================
 * 1. PIPE UNIT
 * =========================================================================== *)

Definition PipeStateK (e f : Z) (mw : nat) : Kind :=
  STRUCT_TYPE {
    "info"    :: FmaInfoK e f ;
    "shiftOp" :: Bit (dataLen mw) ;
    "extOp2"  :: Bit (dataLen mw + dataLen mw) ;
    "mulAcc"  :: Bit (dataLen mw + dataLen mw)
  }.

Section PipeUnit.
  Variable e f xlen : Z.
  Variable mul_stages mul_bps : nat.

  Local Abbreviation mw := (mul_stages * mul_bps)%nat.
  Local Abbreviation dm := (dataLen mw).
  Local Abbreviation SK := (PipeStateK e f mw).

  Definition pipeInit (ty : Kind -> Type) (req : ty (FpReqK e f xlen)) : LetExpr ty SK :=
    LETE info : FmaInfoK e f   <- fmaInfoOf true e f xlen ty req ;
    LetE ua   : FpUnpK e f     <- ##info`"ua" ;
    LetE ub   : FpUnpK e f     <- ##info`"ub" ;
    LetE siga : Bit (f + 1)    <- ##ua`"sig" ;
    LetE sigb : Bit (f + 1)    <- ##ub`"sig" ;
    LetE op1  : Bit dm         <- zext (f + 1) dm (#siga) ;
    LetE op2  : Bit dm         <- zext (f + 1) dm (#sigb) ;
    LetE ext2 : Bit (dm + dm)  <- ZeroExtend dm (#op2) ;
    LetE acc0 : Bit (dm + dm)  <- Const ty (Bit (dm + dm)) Zmod.zero ;
    @RetE ty SK (STRUCT {
      "info"    ::= #info ;
      "shiftOp" ::= #op1 ;
      "extOp2"  ::= #ext2 ;
      "mulAcc"  ::= #acc0
    }).

  Definition pipeStep (ty : Kind -> Type) (st : ty SK) : LetExpr ty SK :=
    LetE shiftOp : Bit dm         <- ##st`"shiftOp" ;
    LetE extOp2  : Bit (dm + dm)  <- ##st`"extOp2" ;
    LetE mulAcc  : Bit (dm + dm)  <- ##st`"mulAcc" ;
    LETE core    : MulCoreState dm <- @mulMultiStep mw ty mul_bps shiftOp extOp2 mulAcc ;
    LetE nShift  : Bit dm         <- ##core`"shiftOp" ;
    LetE nAcc    : Bit (dm + dm)  <- ##core`"mulAcc" ;
    @RetE ty SK ((##st `{ "shiftOp" <- #nShift }) `{ "mulAcc" <- #nAcc }).

  Definition pipeFinish (ty : Kind -> Type) (st : ty SK) : LetExpr ty (FpOutK e f) :=
    LetE info : FmaInfoK e f    <- ##st`"info" ;
    LetE prod : Bit (2 * f + 2) <- trunc (dm + dm) (2 * f + 2) (##st`"mulAcc") ;
    fmaFinishCore true e f ty info prod.

  (* The finish in two steps, for a unit that registers between them (`FpuFU.pipeFU`):
   * alignment and addition, then normalisation and rounding. *)
  Definition pipeMid (ty : Kind -> Type) (st : ty SK) : LetExpr ty (FmaMidK e f) :=
    LetE info : FmaInfoK e f    <- ##st`"info" ;
    LetE prod : Bit (2 * f + 2) <- trunc (dm + dm) (2 * f + 2) (##st`"mulAcc") ;
    fmaStage1 true e f ty info prod.

  Definition pipePost (ty : Kind -> Type) (mid : ty (FmaMidK e f)) : LetExpr ty (FpOutK e f) :=
    fmaStage2 true e f ty mid.

  Definition fpPipeTree : Tree Elem := stagedPipeTree SK mul_stages.

  Definition fpPipeCanEnq (ty : Kind -> Type) := stagedPipeCanEnq SK mul_stages ty.

  Definition fpPipeEnq (ty : Kind -> Type) (req : ty (FpReqK e f xlen)) :=
    @stagedPipeEnq (FpReqK e f xlen) SK mul_stages pipeInit ty req.

  Definition fpPipeRules (ty : Kind -> Type) := stagedPipeAllStageRules SK mul_stages pipeStep ty.

  Definition fpPipeFirst (ty : Kind -> Type) := stagedPipeFirst SK (FpOutK e f) mul_stages pipeFinish ty.

  Definition fpPipeDeq (ty : Kind -> Type) := stagedPipeDeq SK mul_stages ty.

  Definition fpPipeMod : Mod fpPipeTree := stagedPipeMod SK mul_stages pipeStep.
End PipeUnit.

(* ===========================================================================
 * 2. DIVIDE UNIT
 * =========================================================================== *)

Definition DivStateK (e f : Z) : Kind :=
  STRUCT_TYPE {
    "info" :: DivInfoK e f ;
    "rem"  :: Bit (f + 2) ;   (* twice the partial remainder, < 2 * den *)
    "den"  :: Bit (f + 1) ;   (* divisor significand *)
    "quot" :: Bit (f + 3)     (* partial quotient *)
  }.

Section DivUnit.
  Variable e f xlen wlen : Z.

  Local Abbreviation SK := (DivStateK e f).

  Definition divSteps : nat := Z.to_nat (f + 3).

  Definition divInit (ty : Kind -> Type) (req : ty (FpReqK e f xlen)) : LetExpr ty SK :=
    LETE info  : DivInfoK e f <- divInfoOf true e f xlen ty req ;
    LetE ua    : FpUnpK e f   <- ##info`"ua" ;
    LetE ub    : FpUnpK e f   <- ##info`"ub" ;
    LetE siga  : Bit (f + 1)  <- ##ua`"sig" ;
    LetE sigb  : Bit (f + 1)  <- ##ub`"sig" ;
    LetE rem0  : Bit (f + 2)  <- zext (f + 1) (f + 2) (#siga) ;
    LetE quot0 : Bit (f + 3)  <- cst (f + 3) 0 ;
    @RetE ty SK (STRUCT {
      "info" ::= #info ;
      "rem"  ::= #rem0 ;
      "den"  ::= #sigb ;
      "quot" ::= #quot0
    }).

  (* One quotient bit: subtract the divisor if it fits, then shift the remainder. *)
  Definition divStep (ty : Kind -> Type) (st : ty SK) : LetExpr ty SK :=
    LetE rem  : Bit (f + 2) <- ##st`"rem" ;
    LetE den  : Bit (f + 1) <- ##st`"den" ;
    LetE quot : Bit (f + 3) <- ##st`"quot" ;
    LetE denx : Bit (f + 2) <- zext (f + 1) (f + 2) (#den) ;
    LetE ge   : Bool        <- Not (Ult (#rem) (#denx)) ;
    LetE rem1 : Bit (f + 2) <- ITE (#ge) (Sub (#rem) (#denx)) (#rem) ;
    @RetE ty SK
      ((##st `{ "rem" <- Sll (#rem1) (cst (f + 2) 1) })
             `{ "quot" <- Or [ Sll (#quot) (cst (f + 3) 1) ; ITE (#ge) (cst (f + 3) 1) (cst (f + 3) 0) ] }).

  Definition divFinish (ty : Kind -> Type) (st : ty SK) : LetExpr ty (FpOutK e f) :=
    LetE info : DivInfoK e f <- ##st`"info" ;
    LetE q    : Bit (f + 3)  <- ##st`"quot" ;
    LetE stk  : Bool         <- isNotZero (##st`"rem") ;
    divFinishCore true e f ty info q stk.

  Definition divStepsConst (ty : Kind -> Type) (_ : ty (FpReqK e f xlen))
    : LetExpr ty (Bit (iterStepsSz divSteps)) :=
    RetE (Const ty (Bit (iterStepsSz divSteps)) (bits.of_Z (iterStepsSz divSteps) (Z.of_nat divSteps))).

  Definition fpDivTree : Tree Elem := stagedIterTree SK divSteps.

  Definition fpDivCanEnq (ty : Kind -> Type) := stagedIterCanEnq SK divSteps ty.

  Definition fpDivEnq (ty : Kind -> Type) (req : ty (FpReqK e f xlen)) :=
    @stagedIterEnq (FpReqK e f xlen) SK divSteps divStepsConst divInit ty req.

  Definition fpDivStepRule (ty : Kind -> Type) := stagedIterStep SK divSteps divStep ty.

  Definition fpDivFirst (ty : Kind -> Type) := stagedIterFirst SK (FpOutK e f) divSteps divFinish ty.

  Definition fpDivDeq (ty : Kind -> Type) := stagedIterDeq SK divSteps ty.

  Definition fpDivMod : Mod fpDivTree := stagedIterMod SK divSteps divStep.
End DivUnit.

(* ===========================================================================
 * 3. SQUARE-ROOT UNIT
 * =========================================================================== *)

Section SqrtUnit.
  Variable e f xlen wlen : Z.

  Local Abbreviation SK := (SqrtStateK e f).
  Local Abbreviation nSteps := (sqrtSteps f).

  Definition sqrtStepsConst (ty : Kind -> Type) (_ : ty (FpReqK e f xlen))
    : LetExpr ty (Bit (iterStepsSz nSteps)) :=
    RetE (Const ty (Bit (iterStepsSz nSteps)) (bits.of_Z (iterStepsSz nSteps) (Z.of_nat nSteps))).

  Definition fpSqrtTree : Tree Elem := stagedIterTree SK nSteps.

  Definition fpSqrtCanEnq (ty : Kind -> Type) := stagedIterCanEnq SK nSteps ty.

  Definition fpSqrtEnq (ty : Kind -> Type) (req : ty (FpReqK e f xlen)) :=
    @stagedIterEnq (FpReqK e f xlen) SK nSteps sqrtStepsConst (sqrtInit true e f xlen) ty req.

  Definition fpSqrtStepRule (ty : Kind -> Type) := stagedIterStep SK nSteps (sqrtStep e f) ty.

  Definition fpSqrtFirst (ty : Kind -> Type) := stagedIterFirst SK (FpOutK e f) nSteps (sqrtFinish true e f) ty.

  Definition fpSqrtDeq (ty : Kind -> Type) := stagedIterDeq SK nSteps ty.

  Definition fpSqrtMod : Mod fpSqrtTree := stagedIterMod SK nSteps (sqrtStep e f).
End SqrtUnit.

(* ===========================================================================
 * 4. DIVIDE / SQUARE-ROOT UNIT
 * ===========================================================================
 * One iterative unit for both: the same registers hold a division or a square root, and one
 * step is the divide step or the square-root step on them.  Both take `f + 3` steps. *)

Definition DsStateK (e f : Z) : Kind :=
  STRUCT_TYPE {
    "isSqrt" :: Bool ;
    "rm"     :: Bit 3 ;
    "a"      :: Bit (f + e + 1) ;   (* square root: the operand *)
    "ua"     :: FpUnpK e f ;
    "ub"     :: FpUnpK e f ;        (* divide: the divisor *)
    "rem"    :: Bit (f + 5) ;       (* partial remainder (divide: in the low `f + 2` bits) *)
    "big"    :: Bit (2 * f + 6) ;   (* square root: radicand; divide: divisor significand, low bits *)
    "q"      :: Bit (f + 3)         (* partial quotient / root *)
  }.

Section DsUnit.
  Variable e f xlen : Z.

  Local Abbreviation SK := (DsStateK e f).
  Local Abbreviation DK := (DivStateK e f).
  Local Abbreviation QK := (SqrtStateK e f).

  Section Exprs.
    Variable ty : Kind -> Type.

    (* A division, and a square root, in the shared registers; and back. *)
    Definition dsOfDiv (d : ty DK) : Expr ty SK :=
      (STRUCT { "isSqrt" ::= Const ty Bool false ;
               "rm"     ::= ##d`"info"`"rm" ;
               "a"      ::= @cst ty (f + e + 1) 0 ;
               "ua"     ::= ##d`"info"`"ua" ;
               "ub"     ::= ##d`"info"`"ub" ;
               "rem"    ::= zext (f + 2) (f + 5) (##d`"rem") ;
               "big"    ::= zext (f + 1) (2 * f + 6) (##d`"den") ;
               "q"      ::= ##d`"quot" } : Expr ty SK).

    Definition divOfDs (m : ty SK) : Expr ty DK :=
      (STRUCT { "info" ::= STRUCT { "rm" ::= ##m`"rm" ; "ua" ::= ##m`"ua" ; "ub" ::= ##m`"ub" } ;
               "rem"  ::= trunc (f + 5) (f + 2) (##m`"rem") ;
               "den"  ::= trunc (2 * f + 6) (f + 1) (##m`"big") ;
               "quot" ::= ##m`"q" } : Expr ty DK).

    Definition dsOfSqrt (q : ty QK) : Expr ty SK :=
      (STRUCT { "isSqrt" ::= Const ty Bool true ;
               "rm"     ::= ##q`"info"`"rm" ;
               "a"      ::= ##q`"info"`"a" ;
               "ua"     ::= ##q`"info"`"ua" ;
               "ub"     ::= ##q`"info"`"ua" ;
               "rem"    ::= ##q`"rem" ;
               "big"    ::= ##q`"rad" ;
               "q"      ::= ##q`"root" } : Expr ty SK).

    Definition sqrtOfDs (m : ty SK) : Expr ty QK :=
      (STRUCT { "info" ::= STRUCT { "rm" ::= ##m`"rm" ; "a" ::= ##m`"a" ; "ua" ::= ##m`"ua" } ;
               "rad"  ::= ##m`"big" ;
               "rem"  ::= ##m`"rem" ;
               "root" ::= ##m`"q" } : Expr ty QK).
  End Exprs.

  Definition dsInit (ty : Kind -> Type) (req : ty (FpReqK e f xlen)) : LetExpr ty SK :=
    LETE d0 : DK <- divInit e f xlen ty req ;
    LETE q0 : QK <- sqrtInit true e f xlen ty req ;
    RetE (ITE (##req`"op"`"sqrt") (dsOfSqrt ty q0) (dsOfDiv ty d0)).

  Definition dsStep (ty : Kind -> Type) (st : ty SK) : LetExpr ty SK :=
    LetE d  : DK <- divOfDs ty st ;
    LetE q  : QK <- sqrtOfDs ty st ;
    LETE d1 : DK <- divStep e f ty d ;
    LETE q1 : QK <- sqrtStep e f ty q ;
    RetE (ITE (##st`"isSqrt") (dsOfSqrt ty q1) (dsOfDiv ty d1)).

  Definition dsFinish (ty : Kind -> Type) (st : ty SK) : LetExpr ty (FpOutK e f) :=
    LetE d  : DK <- divOfDs ty st ;
    LetE q  : QK <- sqrtOfDs ty st ;
    LETE oD : FpOutK e f <- divFinish e f ty d ;
    LETE oQ : FpOutK e f <- sqrtFinish true e f ty q ;
    RetE (ITE (##st`"isSqrt") (#oQ) (#oD)).
End DsUnit.

(* ===========================================================================
 * 5. TO-INTEGER CONVERSION WITH ONE SHIFTER
 * ===========================================================================
 *
 * `fpToIntH` computes what the core's `fpToInt` computes (`Proof/ToIntShiftProof.v`), with one
 * right shifter where `fpToInt` has a left and a right shifter behind a mux.  The significand
 * is placed at the top of the `xlen + f + 4`-bit window by wiring, and shifted right by
 * `xlen + 1 + f - x` (`x`: unbiased exponent), clamped to the window width: the amount is
 * one subtraction from a constant.  The bits shifted out give the sticky bit.  An operand too
 * large for any integer (`big`) saturates, whatever the shifter gives.
 *
 * `toIntRound` is `fpToInt` from the shifted value on: rounding, range check, saturation.
 *)

Section ToIntUnit.
  Variable e f xlen wlen : Z.
  Variable ty : Kind -> Type.

  Local Abbreviation XK := (Bit (e + 3)).
  Local Abbreviation UK := (FpUnpK e f).
  Local Abbreviation WK := (Bit (xlen + f + 4)).

  (* `nn`: the magnitude times 4, truncated; `stk`: whether the truncation lost anything. *)
  Definition toIntRound (rm : ty (Bit 3)) (isSigned is64 : ty Bool) (ua : ty UK)
    (big : ty Bool) (nn : ty WK) (stk : ty Bool) : LetExpr ty (IntOutK xlen) :=
    LetE s       : Bool     <- ##ua`"sign" ;
    LetE lsb     : Bool     <- bitSet nn 2 ;
    LetE g       : Bool     <- bitSet nn 1 ;
    LetE r       : Bool     <- Or [ bitSet nn 0 ; #stk ] ;
    LetE inc     : Bool     <- roundInc ty rm s lsb g r ;
    LetE inexact : Bool     <- Or [ #g ; #r ] ;
    LetE mm      : WK       <- Add [ Srl (#nn) (cst (xlen + f + 4) 2) ; ITE (#inc) (cst (xlen + f + 4) 1) (cst (xlen + f + 4) 0) ] ;
    LetE posLim  : WK       <- ITE (#is64)
                                 (ITE (#isSigned) (cst (xlen + f + 4) (2 ^ (xlen - 1) - 1)) (cst (xlen + f + 4) (2 ^ xlen - 1)))
                                 (ITE (#isSigned) (cst (xlen + f + 4) (2 ^ (wlen - 1) - 1)) (cst (xlen + f + 4) (2 ^ wlen - 1))) ;
    LetE negLim  : WK       <- ITE (#isSigned)
                                 (ITE (#is64) (cst (xlen + f + 4) (2 ^ (xlen - 1))) (cst (xlen + f + 4) (2 ^ (wlen - 1))))
                                 (cst (xlen + f + 4) 0) ;
    LetE inRange : Bool     <- And [ Not (#big) ; Not (##ua`"inf") ; Not (##ua`"nan") ;
                                     Not (Ult (ITE (#s) (#negLim) (#posLim)) (#mm)) ] ;
    LetE val     : Bit xlen <- trunc (xlen + f + 4) xlen (ITE (#s) (Neg (#mm)) (#mm)) ;
    LetE satPos  : Bit xlen <- trunc (xlen + f + 4) xlen (#posLim) ;
    LetE satNeg  : Bit xlen <- trunc (xlen + f + 4) xlen (Neg (#negLim)) ;
    LetE sat     : Bit xlen <- ITE (And [ #s ; Not (##ua`"nan") ]) (#satNeg) (#satPos) ;
    LetE raw     : Bit xlen <- ITE (##ua`"zero") (cst xlen 0) (ITE (#inRange) (#val) (#sat)) ;
    LetE res     : Bit xlen <- ITE (#is64) (#raw) (sextW xlen wlen ty raw) ;
    LetE nv      : Bool     <- And [ Not (##ua`"zero") ; Not (#inRange) ] ;
    LetE nx      : Bool     <- And [ Not (##ua`"zero") ; #inRange ; #inexact ] ;
    RetE (mkIntOut xlen ty (#res) (mkFlags ty (#nv) (ConstBool false) (ConstBool false) (ConstBool false) (#nx))).

  Definition fpToIntH (rm : ty (Bit 3)) (isSigned is64 : ty Bool) (ua : ty UK) : LetExpr ty (IntOutK xlen) :=
    LetE xv   : XK          <- ##ua`"exp" ;
    LetE big  : Bool        <- Slt (cst (e + 3) (xlen + 1 + expOff true e)) (#xv) ;
    LetE amt0 : XK          <- Sub (cst (e + 3) (xlen + 1 + f + expOff true e)) (#xv) ;
    LetE amt  : XK          <- ITE (Ult (#amt0) (cst (e + 3) (xlen + f + 4))) (#amt0) (cst (e + 3) (xlen + f + 4)) ;
    LetE sig  : Bit (f + 1) <- ##ua`"sig" ;
    LetE top  : WK          <- Sll (zext (f + 1) (xlen + f + 4) (#sig)) (cst (xlen + f + 4) (xlen + 3)) ;
    LetE nn   : WK          <- Srl (#top) (#amt) ;
    LetE stk  : Bool        <- isNotZero (And [ #top ; Not (Sll (cst (xlen + f + 4) (-1)) (#amt)) ]) ;
    toIntRound rm isSigned is64 ua big nn stk.

  (* The to-integer operations (`toIntCore` of the core, with `fpToIntH`). *)
  Definition toIntCoreH (op : ty FpOpDK) (rm : ty (Bit 3)) (a b : ty (FpBits e f)) (ua ub : ty UK)
    : LetExpr ty (IntOutK xlen) :=
    LetE md    : Bit 2        <- ##op`"mode" ;
    LetE qt    : Bool         <- ##op`"quiet" ;
    LetE cvSg  : Bool         <- Not (##op`"unsigned") ;
    LetE cv64  : Bool         <- ##op`"wide" ;
    LETE oFI   : IntOutK xlen <- fpToIntH rm cvSg cv64 ua ;
    LETE oCmp  : IntOutK xlen <- fpCompare e f xlen ty md qt a b ua ub ;
    LETE oCls  : IntOutK xlen <- fpClass e f xlen ty a ua ;
    RetE (ITE (##op`"cvtFI") (#oFI)
         (ITE (##op`"cmp") (#oCmp)
         (#oCls))).
End ToIntUnit.
