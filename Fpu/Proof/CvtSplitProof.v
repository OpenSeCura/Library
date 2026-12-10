(*
 * A FORMAT CONVERSION IN TWO PARTS
 *
 * `cvtFF_split`: the conversion `cvtFF` is `cvtPre` on the unpacked source followed by `cvtPost`
 * (rounding in the target format).  The unpacked significand has its top bit set, so the
 * leading-zero count inside `cvtFF`'s `normRound` is zero and `normRound` is `roundPack` on the
 * top bits of the window (`normRound_top`).
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Import Util UtilLemmas.
From Fpu Require Import FpCore FpuUnitsProof.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope guru_scope.
Local Open Scope string_scope.

Section NormTop.
  Variable bm : bool.
  Variable e f : Z.
  Hypothesis He : 0 <= e.

  Lemma normRound_top : forall W s x (wsig : bits W) st rm,
    1 <= W -> st = false -> 2 ^ (W - 1) <= Zmod.to_Z wsig ->
    evalLetExpr (normRound bm e f type W s x wsig st rm) =
    evalLetExpr (roundPack bm e f type s x
      (evalExpr (trunc W (f + 3) (Srl (Var type (Bit W) wsig) (cst W (W - (f + 3))))))
      (evalExpr (isNotZero (And [ Var type (Bit W) wsig ; cst W (2 ^ (W - (f + 3)) - 1) ]))) rm).
  Proof.
    intros W s x wsig st rm HW -> Hw.
    unfold normRound; cbn [evalLetExpr].
    rewrite (clz_top W (e + 3) wsig HW Hw).
    assert (Hr : 0 <= Zmod.to_Z wsig < 2 ^ W) by (apply bits.unsigned_range; lia).
    assert (E0 : Zmod.to_Z (Zmod.of_Z (2 ^ (e + 3)) 0) = 0).
    { rewrite Zmod.unsigned_of_Z; apply Z.mod_0_l; assert (0 < 2 ^ (e + 3)) by (apply Z.pow_pos_nonneg; lia); lia. }
    assert (E1 : evalExpr (Sll (Var type (Bit W) wsig) (Var type (Bit (e + 3)) (Zmod.of_Z (2 ^ (e + 3)) 0))) = wsig).
    { cbn [evalExpr]; apply Zmod.unsigned_inj.
      rewrite Zmod.unsigned_slu, E0, Z.shiftl_0_r; apply Z.mod_small; exact Hr. }
    assert (E2 : evalExpr (Sub (Var type (Bit (e + 3)) x) (Var type (Bit (e + 3)) (Zmod.of_Z (2 ^ (e + 3)) 0))) = x).
    { rewrite (sub_eval (e + 3) ltac:(lia)); cbn [evalExpr]; rewrite Zmod.of_Z_0, Zmod.sub_0_r; reflexivity. }
    assert (E3 : evalExpr (And [ isZero (Var type (Bit W) wsig) ; Not (Var type Bool false) ]) = false).
    { assert (Hz : evalExpr (isZero (Var type (Bit W) wsig)) = false).
      { cbn [evalExpr isZero isEq KindCustomInd getDefault].
        destruct (Zmod.eqb_spec wsig Zmod.zero) as [Hz | Hz]; [| reflexivity].
        rewrite Hz, Zmod.unsigned_0 in Hw.
        assert (0 < 2 ^ (W - 1)) by (apply Z.pow_pos_nonneg; lia); lia. }
      cbn [evalExpr fold_left map evalAndBinary evalBinary KindCustomInd getDefault InvDefault evalNot].
      rewrite Hz; reflexivity. }
    rewrite E1, E2.
    match goal with |- evalExpr (ITE (Var type Bool ?c) ?a (Var type ?K ?r)) = _ =>
      change (evalExpr (ITE (Var type Bool c) a (Var type K r))) with (if c then evalExpr a else r) end.
    rewrite E3.
    reflexivity.
  Qed.
End NormTop.

Section CvtSplit.
  Variable e1 f1 e2 f2 : Z.
  Hypothesis He2 : 0 <= e2.
  Hypothesis Hf1 : 0 <= f1.
  Hypothesis Hf2 : 0 <= f2.

  Local Abbreviation ww := (Z.max (f1 + 1) (f2 + 3)).

  (* The window of a conversion has its top bit set. *)
  Lemma cvt_wsig_ge : forall sig : bits (f1 + 1), 2 ^ f1 <= Zmod.to_Z sig ->
    2 ^ (ww - 1) <= Zmod.to_Z (evalExpr (Sll (zext (f1 + 1) ww (Var type (Bit (f1 + 1)) sig)) (cst ww (ww - (f1 + 1))))).
  Proof.
    intros sig Hs.
    pose proof (bits.unsigned_range sig ltac:(lia)) as Hr.
    change (2 ^ (ww - 1) <= Zmod.to_Z (Zmod.slu (evalExpr (zext (f1 + 1) ww (Var type (Bit (f1 + 1)) sig)))
                                         (Zmod.to_Z (Zmod.of_Z (2 ^ ww) (ww - (f1 + 1)))))).
    assert (Hk : Zmod.to_Z (Zmod.of_Z (2 ^ ww) (ww - (f1 + 1))) = ww - (f1 + 1)).
    { rewrite Zmod.unsigned_of_Z; apply Z.mod_small; split; [lia |].
      apply Z.lt_le_trans with (2 ^ (ww - (f1 + 1))); [apply Z.pow_gt_lin_r; lia | apply Z.pow_le_mono_r; lia]. }
    rewrite Zmod.unsigned_slu, Hk, unsigned_zext by lia; cbn [evalExpr].
    rewrite Z.shiftl_mul_pow2 by lia.
    assert (Hp : 2 ^ ww = 2 ^ (f1 + 1) * 2 ^ (ww - (f1 + 1))) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hq : 2 ^ (ww - 1) = 2 ^ f1 * 2 ^ (ww - (f1 + 1))) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (0 < 2 ^ (ww - (f1 + 1))) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.mod_small by (split; [nia | rewrite Hp; nia]).
    rewrite Hq; nia.
  Qed.

  Theorem cvtFF_split : forall rm a,
    evalLetExpr (cvtFF true e1 f1 e2 f2 type rm a) =
    evalLetExpr (cvtPost true e2 f2 type rm
      (evalLetExpr (cvtPre true e1 f1 e2 f2 type (evalLetExpr (fpUnpack true e1 f1 type a))))).
  Proof.
    intros rm a.
    pose proof (fpUnpack_sig_ge e1 f1 a Hf1) as Hsig.
    unfold cvtFF; cbn [evalLetExpr].
    set (U := evalLetExpr (fpUnpack true e1 f1 type a)) in *.
    match goal with |- context [normRound true e2 f2 type ?W ?s ?x ?w ?st rm] =>
      rewrite (normRound_top true e2 f2 He2 W s x w st rm ltac:(lia) eq_refl (cvt_wsig_ge _ Hsig)) end.
    reflexivity.
  Qed.
End CvtSplit.
