(*
 * FROM A PACKET TO THE IEEE THEOREMS
 *
 * The contract speaks of the spec's `execSem`, which applies the pure result function
 * `execResOf pkt rm a b c x` to the state.  The Flocq theorems of this directory speak of the
 * reference core called on one family (`faddRef rm a b`, ...).  This file joins the two.
 *
 * `execResOf_<family>` (one per own-format family): for a packet of that family, the spec's
 * result is the reference-core call of that family, with the options taken from the packet,
 * the operands the family does not read replaced by zero, and `writesF` telling whether the
 * result goes to an f register.  Each chains directly to the family's Flocq theorem.
 *
 * `spec_<instruction>_ieee` (one per family; FADD and FSUB separately): the fields of the spec's
 * result for a packet are those of Flocq's operation, with its flags, and `writesF` as it
 * should be.  `execSem_res`, `applyRes_f` and `applyRes_x` carry any of them to the state;
 * `spec_fadd_state` writes that out for FADD.
 *
 * Not covered here: the narrow conversions (`cvtN`), whose format selection and NaN-boxing are
 * outside the per-family reference calls.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Import Util UtilLemmas.
From Fpu Require Import FpCore FpCoreRef FpuArch SpecFpu SpecFpuLemmas.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Fpu.FlocqProof Require Import Glue Flags Add Mul Fma Div Sqrt Misc CvtFI CvtIF CvtRound.

Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope guru_scope.

Section SpecIeee.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Variable narrow : list FpFmt.

  Local Abbreviation e := (fmtE F).
  Local Abbreviation f := (fmtF F).
  Local Abbreviation flen := (fmtW F).
  Local Abbreviation PktK := (FpuPktK narrow).
  Local Abbreviation OpK := (FpuOpK narrow).

  (* The spec's result record from a reference-core result. *)
  Definition resOfRef (o : type (FpResK e f xlen)) (writesF : bool) : type (FpuResK F xlen) :=
    (o @% "res" ,, (o @% "xres" ,, (o @% "flags" ,, (writesF ,, tt)))).

  (* The family test and the options of a packet's operation. *)
  Local Set Warnings "-non-reversible-notation".
  Local Abbreviation isFam pkt k := (evalExpr ((Var type OpK (pkt @% "op")) `? k) = true).
  Local Abbreviation optOf pkt k := (evalExpr ((Var type OpK (pkt @% "op")) `! k)).

  Local Ltac open_fam Ht :=
    apply (tagTest_eq narrow) in Ht;
    match goal with p : type PktK |- _ => destruct p as [[?d ?t] ?pk] end;
    cbn in Ht; subst.

  Local Ltac need := first [intros _; reflexivity | intros Hn; discriminate Hn].

  (* The decoded operation of the opened packet is `odv`. *)
  Local Ltac dec_is odv :=
    rewrite (execResOf_main F xlen wlen narrow false) by reflexivity;
    unfold mainResV; cbv zeta;
    match goal with |- context [decOp narrow ?o] =>
      let Hd := fresh "Hd" in
      assert (Hd : decOp narrow o = odv) by reflexivity; rewrite !Hd; clear Hd end.

  (* Replace the operands the family does not read by zero. *)
  Local Ltac zero_abc a' b' c' :=
    match goal with |- context [reqT F xlen ?od ?rm ?a ?b ?c ?x] =>
      rewrite !(fpuCompute_indep F xlen wlen false od rm a b c a' b' c' x) by need end.
  Local Ltac zero_x :=
    match goal with |- context [reqT F xlen ?od ?rm ?a ?b ?c ?x] =>
      rewrite !(fpuCompute_indep_x F xlen wlen false od rm a b c x Zmod.zero eq_refl) end.

  (* FADD / FSUB *)
  Lemma execResOf_add : forall (pkt : type PktK) rm a b c x, isFam pkt "add" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (if (optOf pkt "add") @% "negB" then fsubRef e f xlen wlen rm a b else faddRef e f xlen wlen rm a b) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [if ?n then _ else _] => set (nb := n) end.
    dec_is (opAdd nb); zero_abc a b (Zmod.zero : bits flen); zero_x.
    destruct nb; reflexivity.
  Qed.

  (* FMUL *)
  Lemma execResOf_mul : forall (pkt : type PktK) rm a b c x, isFam pkt "mul" ->
    execResOf false F xlen wlen narrow pkt rm a b c x = resOfRef (fmulRef e f xlen wlen rm a b) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    dec_is opMul; zero_abc a b (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FMADD / FMSUB / FNMSUB / FNMADD *)
  Lemma execResOf_fma : forall (pkt : type PktK) rm a b c x, isFam pkt "fma" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (ffmaRef e f xlen wlen ((optOf pkt "fma") @% "negProd") ((optOf pkt "fma") @% "negAdd") rm a b c) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [ffmaRef _ _ _ _ ?p ?n] => set (np := p); set (na := n) end.
    dec_is (opFma np na); zero_x; reflexivity.
  Qed.

  (* FDIV *)
  Lemma execResOf_div : forall (pkt : type PktK) rm a b c x, isFam pkt "div" ->
    execResOf false F xlen wlen narrow pkt rm a b c x = resOfRef (fdivRef e f xlen wlen rm a b) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    dec_is opDiv; zero_abc a b (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FSQRT *)
  Lemma execResOf_sqrt : forall (pkt : type PktK) rm a b c x, isFam pkt "sqrt" ->
    execResOf false F xlen wlen narrow pkt rm a b c x = resOfRef (fsqrtRef e f xlen wlen rm a) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    dec_is opSqrt; zero_abc a (Zmod.zero : bits flen) (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FMIN / FMAX / FMINM / FMAXM *)
  Lemma execResOf_minmax : forall (pkt : type PktK) rm a b c x, isFam pkt "minmax" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (miscRef e f xlen wlen
                (mkOp true false false false ((optOf pkt "minmax") @% "isMax") ((optOf pkt "minmax") @% "nanProp") Zmod.zero false)
                rm a b) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [mkOp _ _ _ _ ?p ?n _ _] => set (im := p); set (np := n) end.
    dec_is (mkOp true false false false im np Zmod.zero false); zero_abc a b (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FSGNJ / FSGNJN / FSGNJX *)
  Lemma execResOf_sgnj : forall (pkt : type PktK) rm a b c x, isFam pkt "sgnj" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (miscRef e f xlen wlen (mkOp false true false false false false ((optOf pkt "sgnj") @% "mode") false) rm a b) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [mkOp _ _ _ _ _ _ ?m _] => set (md := m) end.
    dec_is (mkOp false true false false false false md false); zero_abc a b (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FEQ / FLT / FLE / FLTQ / FLEQ: the result goes to an integer register. *)
  Lemma execResOf_cmp : forall (pkt : type PktK) rm a b c x, isFam pkt "cmp" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (miscRef e f xlen wlen
                (mkOp false false true false false false ((optOf pkt "cmp") @% "mode") ((optOf pkt "cmp") @% "quiet")) rm a b) false.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [mkOp _ _ _ _ _ _ ?m ?q] => set (md := m); set (qt := q) end.
    dec_is (mkOp false false true false false false md qt); zero_abc a b (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FCLASS: the result goes to an integer register. *)
  Lemma execResOf_fclass : forall (pkt : type PktK) rm a b c x, isFam pkt "fclass" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (miscRef e f xlen wlen (mkOp false false false true false false Zmod.zero false) rm a Zmod.zero) false.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    dec_is (mkOp false false false true false false Zmod.zero false).
    zero_abc a (Zmod.zero : bits flen) (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FCVT.{W,WU,L,LU}.fmt: the result goes to an integer register. *)
  Lemma execResOf_cvtFI : forall (pkt : type PktK) rm a b c x, isFam pkt "cvtFI" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (cvtFIRef e f xlen wlen rm ((optOf pkt "cvtFI") @% "unsigned") ((optOf pkt "cvtFI") @% "wide") a) false.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [cvtFIRef _ _ _ _ _ ?u0 ?w0] => set (u := u0); set (w := w0) end.
    dec_is (opFI u w); zero_abc a (Zmod.zero : bits flen) (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* FCVT.fmt.{W,WU,L,LU}: reads the integer operand only. *)
  Lemma execResOf_cvtIF : forall (pkt : type PktK) rm a b c x, isFam pkt "cvtIF" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (cvtIFRef e f xlen wlen rm ((optOf pkt "cvtIF") @% "unsigned") ((optOf pkt "cvtIF") @% "wide") x) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [cvtIFRef _ _ _ _ _ ?u0 ?w0] => set (u := u0); set (w := w0) end.
    dec_is (opIF u w); zero_abc (Zmod.zero : bits flen) (Zmod.zero : bits flen) (Zmod.zero : bits flen); reflexivity.
  Qed.

  (* FROUND / FROUNDNX *)
  Lemma execResOf_round : forall (pkt : type PktK) rm a b c x, isFam pkt "round" ->
    execResOf false F xlen wlen narrow pkt rm a b c x =
    resOfRef (frndRef e f xlen wlen rm ((optOf pkt "round") @% "nx") a) true.
  Proof.
    intros pkt rm a b c x Ht; open_fam Ht.
    match goal with |- context [frndRef _ _ _ _ _ ?n0] => set (nx := n0) end.
    dec_is (opRnd nx); zero_abc a (Zmod.zero : bits flen) (Zmod.zero : bits flen); zero_x; reflexivity.
  Qed.

  (* ---------------------------------------------------------------------------
   * The chain to IEEE 754, written out for FADD
   * --------------------------------------------------------------------------- *)

  Hypothesis Hf : 2 <= f.
  Hypothesis Hpe : f + 1 < 2 ^ (e - 1).

  Local Instance precGtS : FLX.Prec_gt_0 (f + 1) := prec_gt_0 e f Hf.
  Local Instance precLtS : Prec_lt_emax (f + 1) (2 ^ (e - 1)) := prec_lt_emax e f Hpe.

  (* The spec's result for an FADD packet is Flocq's `Bplus` of the two operands, with its flags. *)
  Theorem spec_fadd_ieee : forall (pkt : type PktK) rm a b c x,
    isFam pkt "add" -> (optOf pkt "add") @% "negB" = false ->
    let r := execResOf false F xlen wlen narrow pkt rm a b c x in
    r @% "res" = ofB e f Hf (BinarySingleNaN.Bplus (modeOf rm) (toB e f Hf Hpe a) (toB e f Hf Hpe b)) /\
    r @% "flags" = addFlags e f Hf Hpe rm a b /\
    r @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht Hn r; unfold r; rewrite (execResOf_add pkt rm a b c x Ht), Hn.
    destruct (fadd_flocq_holds e f xlen wlen Hf Hpe rm a b) as [Hr Hfl].
    split; [exact Hr | split; [exact Hfl | reflexivity]].
  Qed.

  (* The same on the state: an FADD writes `rd` with `Bplus` of registers `rs1` and `rs2` in the
   * resolved rounding mode, ORs the flags into `fflags`, and sets `fs` to Dirty. *)
  Theorem spec_fadd_state : forall (s : ArchSt flen) (pkt : type PktK) x,
    isFam pkt "add" -> (optOf pkt "add") @% "negB" = false ->
    let rm := rmOf pkt (archFrm flen s) in
    let a := archFpr flen s (pktRs1 pkt) in
    let b := archFpr flen s (pktRs2 pkt) in
    execSem false F xlen wlen narrow s pkt x =
    archSetFs flen
      (archSetFflags flen
         (archSetFpr flen s (pktRd pkt)
            (ofB e f Hf (BinarySingleNaN.Bplus (modeOf rm) (toB e f Hf Hpe a) (toB e f Hf Hpe b))))
         (Zmod.or (archFflags flen s) (addFlags e f Hf Hpe rm a b)))
      dirtyZ.
  Proof.
    intros s pkt x Ht Hn rm a b.
    destruct (spec_fadd_ieee pkt rm a b (archFpr flen s (pktRs3 pkt)) x Ht Hn) as [Hr [Hfl Hw]].
    unfold execSem, applyRes, execRes; fold rm a b.
    rewrite Hr, Hfl, Hw; reflexivity.
  Qed.

  (* ---------------------------------------------------------------------------
   * The same chain for every other family
   * --------------------------------------------------------------------------- *)

  (* Reading the fields of the spec's result record. *)
  Lemma chainF : forall (o : type (FpResK e f xlen)) wf v fl,
    o @% "res" = v -> o @% "flags" = fl ->
    (resOfRef o wf) @% "res" = v /\ (resOfRef o wf) @% "flags" = fl /\ (resOfRef o wf) @% "writesF" = wf.
  Proof. intros o wf v fl <- <-; repeat split. Qed.

  Lemma chainX : forall (o : type (FpResK e f xlen)) wf v fl,
    o @% "xres" = v -> o @% "flags" = fl ->
    (resOfRef o wf) @% "xres" = v /\ (resOfRef o wf) @% "flags" = fl /\ (resOfRef o wf) @% "writesF" = wf.
  Proof. intros o wf v fl <- <-; repeat split. Qed.

  Local Abbreviation toBv := (toB e f Hf Hpe).
  Local Abbreviation ofBv := (ofB e f Hf).
  Local Abbreviation resOf pkt rm a b c x := (execResOf false F xlen wlen narrow pkt rm a b c x).

  (* FSUB: `Bminus`. *)
  Theorem spec_fsub_ieee : forall (pkt : type PktK) rm a b c x,
    isFam pkt "add" -> (optOf pkt "add") @% "negB" = true ->
    (resOf pkt rm a b c x) @% "res" = ofBv (BinarySingleNaN.Bminus (modeOf rm) (toBv a) (toBv b)) /\
    (resOf pkt rm a b c x) @% "flags" = subFlags e f Hf Hpe rm a b /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht Hn; rewrite (execResOf_add pkt rm a b c x Ht), Hn.
    destruct (fsub_flocq_holds e f xlen wlen Hf Hpe rm a b) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FMUL: `Bmult`. *)
  Theorem spec_fmul_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "mul" ->
    (resOf pkt rm a b c x) @% "res" = ofBv (BinarySingleNaN.Bmult (modeOf rm) (toBv a) (toBv b)) /\
    (resOf pkt rm a b c x) @% "flags" = mulFlags e f Hf Hpe rm a b /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_mul pkt rm a b c x Ht).
    destruct (fmul_flocq_holds e f xlen wlen Hf Hpe rm a b) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FMADD / FMSUB / FNMSUB / FNMADD: `Bfma`, with the product and the addend negated as the
   * packet says. *)
  Theorem spec_fma_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "fma" ->
    let np := (optOf pkt "fma") @% "negProd" in
    let na := (optOf pkt "fma") @% "negAdd" in
    (resOf pkt rm a b c x) @% "res" =
      ofBv (BinarySingleNaN.Bfma (modeOf rm) (sgnF e f np (toBv a)) (toBv b) (sgnF e f na (toBv c))) /\
    (resOf pkt rm a b c x) @% "flags" = fmaFlags e f Hf Hpe np na rm a b c /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht np na; rewrite (execResOf_fma pkt rm a b c x Ht); fold np na.
    destruct (ffma_flocq_thm e f xlen wlen Hf Hpe np na rm a b c) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FDIV: `Bdiv`. *)
  Theorem spec_fdiv_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "div" ->
    (resOf pkt rm a b c x) @% "res" = ofBv (BinarySingleNaN.Bdiv (modeOf rm) (toBv a) (toBv b)) /\
    (resOf pkt rm a b c x) @% "flags" = divFlags e f Hf Hpe rm a b /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_div pkt rm a b c x Ht).
    destruct (fdiv_flocq_holds e f xlen wlen Hf Hpe rm a b) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FSQRT: `Bsqrt`. *)
  Theorem spec_fsqrt_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "sqrt" ->
    (resOf pkt rm a b c x) @% "res" = ofBv (BinarySingleNaN.Bsqrt (modeOf rm) (toBv a)) /\
    (resOf pkt rm a b c x) @% "flags" = sqrtFlags e f Hf Hpe rm a /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_sqrt pkt rm a b c x Ht).
    destruct (fsqrt_flocq_ok e f xlen wlen Hf Hpe rm a) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FMIN / FMAX / FMINM / FMAXM: `mmSpec` (via `Bcompare` and `Bsign`); invalid for a signaling NaN. *)
  Theorem spec_fminmax_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "minmax" ->
    (resOf pkt rm a b c x) @% "res" =
      mmSpec e f Hf Hpe ((optOf pkt "minmax") @% "isMax") ((optOf pkt "minmax") @% "nanProp") a b /\
    (resOf pkt rm a b c x) @% "flags" = mkFl (isSNaN e f Hf Hpe a || isSNaN e f Hf Hpe b) false false false false /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_minmax pkt rm a b c x Ht).
    destruct (fminmax_flocq e f xlen wlen Hf Hpe ((optOf pkt "minmax") @% "isMax") ((optOf pkt "minmax") @% "nanProp") rm a b)
      as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FSGNJ / FSGNJN / FSGNJX: the bit-level `sjSpec`; no flag. *)
  Theorem spec_fsgnj_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "sgnj" ->
    (resOf pkt rm a b c x) @% "res" = sjSpec e f ((optOf pkt "sgnj") @% "mode") a b /\
    (resOf pkt rm a b c x) @% "flags" = mkFl false false false false false /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_sgnj pkt rm a b c x Ht).
    destruct (fsgnj_bits e f xlen wlen Hf Hpe ((optOf pkt "sgnj") @% "mode") rm a b) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* FEQ / FLT / FLE / FLTQ / FLEQ: the bit selected from `Bcompare`, to an integer register. *)
  Theorem spec_fcmp_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "cmp" ->
    let md := (optOf pkt "cmp") @% "mode" in
    (resOf pkt rm a b c x) @% "xres" =
      Zmod.of_Z _ (b2z (cmpBit md (BinarySingleNaN.Bcompare (toBv a) (toBv b)))) /\
    (resOf pkt rm a b c x) @% "flags" = cmpFlags e f Hf Hpe md ((optOf pkt "cmp") @% "quiet") a b /\
    (resOf pkt rm a b c x) @% "writesF" = false.
  Proof.
    intros pkt rm a b c x Ht md; rewrite (execResOf_cmp pkt rm a b c x Ht); fold md.
    destruct (fcmp_flocq e f xlen wlen Hf Hpe md ((optOf pkt "cmp") @% "quiet") rm a b) as [Hr Hfl]; exact (chainX _ _ _ _ Hr Hfl).
  Qed.

  (* FCLASS: the class mask, to an integer register; no flag. *)
  Theorem spec_fclass_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "fclass" ->
    (resOf pkt rm a b c x) @% "xres" = Zmod.of_Z _ (fclassMask e f Hf Hpe a) /\
    (resOf pkt rm a b c x) @% "flags" = mkFl false false false false false /\
    (resOf pkt rm a b c x) @% "writesF" = false.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_fclass pkt rm a b c x Ht).
    destruct (fclass_flocq e f xlen wlen Hf Hpe rm a Zmod.zero) as [Hr Hfl]; exact (chainX _ _ _ _ Hr Hfl).
  Qed.

  (* FROUND / FROUNDNX: `Bnearbyint`. *)
  Theorem spec_fround_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "round" ->
    (resOf pkt rm a b c x) @% "res" = ofBv (BinarySingleNaN.Bnearbyint (modeOf rm) (toBv a)) /\
    (resOf pkt rm a b c x) @% "flags" = rndFlags e f Hf Hpe rm ((optOf pkt "round") @% "nx") a /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht; rewrite (execResOf_round pkt rm a b c x Ht).
    destruct (fround_flocq_holds e f xlen wlen Hf Hpe rm ((optOf pkt "round") @% "nx") a) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* The conversions with an integer need the integer-width conditions. *)
  Hypothesis Hwl : 1 <= wlen <= xlen.
  Hypothesis Hxl : xlen + 4 <= 7 * 2 ^ (e - 1).

  (* FCVT.{W,WU,L,LU}.fmt: the saturating integer `fiSpec`, to an integer register. *)
  Theorem spec_fcvtFI_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "cvtFI" ->
    let u := (optOf pkt "cvtFI") @% "unsigned" in
    let w := (optOf pkt "cvtFI") @% "wide" in
    (resOf pkt rm a b c x) @% "xres" = fst (fiSpec e f xlen wlen Hf Hpe rm u w a) /\
    (resOf pkt rm a b c x) @% "flags" = snd (fiSpec e f xlen wlen Hf Hpe rm u w a) /\
    (resOf pkt rm a b c x) @% "writesF" = false.
  Proof.
    intros pkt rm a b c x Ht u w; rewrite (execResOf_cvtFI pkt rm a b c x Ht); fold u w.
    destruct (cvtFI_flocq_holds e f xlen wlen Hf Hpe Hwl Hxl rm u w a) as [Hr Hfl]; exact (chainX _ _ _ _ Hr Hfl).
  Qed.

  (* FCVT.fmt.{W,WU,L,LU}: `binary_normalize` of the integer operand. *)
  Theorem spec_fcvtIF_ieee : forall (pkt : type PktK) rm a b c x, isFam pkt "cvtIF" ->
    let u := (optOf pkt "cvtIF") @% "unsigned" in
    let w := (optOf pkt "cvtIF") @% "wide" in
    (resOf pkt rm a b c x) @% "res" =
      ofBv (BinarySingleNaN.binary_normalize (f + 1) (2 ^ (e - 1)) precGtS precLtS (modeOf rm) (intOf xlen wlen u w x) 0 false) /\
    (resOf pkt rm a b c x) @% "flags" = finiteFlags (f + 1) (2 ^ (e - 1)) (modeOf rm) (Rdefinitions.IZR (intOf xlen wlen u w x)) /\
    (resOf pkt rm a b c x) @% "writesF" = true.
  Proof.
    intros pkt rm a b c x Ht u w; rewrite (execResOf_cvtIF pkt rm a b c x Ht); fold u w.
    destruct (cvtIF_flocq_holds e f xlen wlen Hf Hpe Hwl Hxl rm u w x) as [Hr Hfl]; exact (chainF _ _ _ _ Hr Hfl).
  Qed.

  (* ---------------------------------------------------------------------------
   * From the result to the state, for any family
   * --------------------------------------------------------------------------- *)

  (* The spec's step reads the operands from the state and applies the result. *)
  Theorem execSem_res : forall (s : ArchSt flen) (pkt : type PktK) x,
    execSem false F xlen wlen narrow s pkt x =
    applyRes F xlen s (pktRd pkt)
      (resOf pkt (rmOf pkt (archFrm flen s)) (archFpr flen s (pktRs1 pkt)) (archFpr flen s (pktRs2 pkt))
             (archFpr flen s (pktRs3 pkt)) x).
  Proof. reflexivity. Qed.

  (* A result for an f register: `rd` is written, the flags are ORed in, `fs` becomes Dirty. *)
  Theorem applyRes_f : forall (s : ArchSt flen) rd (r : type (FpuResK F xlen)), r @% "writesF" = true ->
    applyRes F xlen s rd r =
    archSetFs flen (archSetFflags flen (archSetFpr flen s rd (r @% "res")) (Zmod.or (archFflags flen s) (r @% "flags"))) dirtyZ.
  Proof. intros s rd r Hw; unfold applyRes; rewrite Hw; reflexivity. Qed.

  (* A result for an integer register: no f register is written. *)
  Theorem applyRes_x : forall (s : ArchSt flen) rd (r : type (FpuResK F xlen)), r @% "writesF" = false ->
    applyRes F xlen s rd r =
    archSetFs flen (archSetFflags flen s (Zmod.or (archFflags flen s) (r @% "flags"))) dirtyZ.
  Proof. intros s rd r Hw; unfold applyRes; rewrite Hw; reflexivity. Qed.
End SpecIeee.
