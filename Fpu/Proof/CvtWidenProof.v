(*
 * WIDENING A NARROW FORMAT WITHOUT A CLAMP
 *
 * `cvtPre_widen_unpack`: for a source format no wider than the target (`e1 <= e2`, `f1 <= f2`),
 * the wiring-only extension `cvtWiden` followed by the rebias `cvtWideFin` is `cvtPre` on the
 * unpacked source.  The exponent of an unpacked value lies in `[-(f1 + 1), 2^e1 - 1]`
 * (`fpUnpack_exp_rng`), which is inside the target's clamp range, so `cvtPre`'s clamp never
 * fires; and the target's window holds every source bit, so its sticky bit is false.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Import Util UtilLemmas.
From Fpu Require Import FpCore FpuUnitsProof ExpShift FpCoreRefProof.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope guru_scope.
Local Open Scope string_scope.

Lemma fpUnpack_exp_rng : forall e f (a : type (FpBits e f)), 1 <= e -> 0 <= f -> f + 1 <= 2 ^ (e + 2) ->
  - (f + 1) <= Zmod.signed ((evalLetExpr (fpUnpack true e f type a)) @% "exp") <= 2 ^ e - 1.
Proof.
  intros e f a He Hf Hfe.
  unfold fpUnpack; cbn [evalLetExpr].
  cbn [evalExpr readDiffTupleStr getFinStructOption String.eqb Ascii.eqb fst eqb readDiffTuple
       finNum Fst Snd mapDiffTuple fold_left map evalOrBinary evalBinary KindCustomInd getDefault cst].
  cbn [snd evalExpr].
  unfold expUnpack.
  match goal with |- context [Sub (Var _ _ ?A) (Var _ _ ?B)] => set (eb := A); set (lz := B) end.
  assert (Hp : 0 < 2 ^ e) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp3 : 2 ^ (e + 3) = 8 * 2 ^ e) by (rewrite Z.pow_add_r by lia; lia).
  assert (Hp2 : 2 ^ (e + 2) = 4 * 2 ^ e) by (rewrite Z.pow_add_r by lia; lia).
  assert (Hpe : 2 <= 2 ^ e) by (change 2 with (2 ^ 1) at 1; apply Z.pow_le_mono_r; lia).
  assert (Heb : 0 <= Zmod.to_Z eb <= 2 ^ e - 1).
  { unfold eb; match goal with |- context [if ?c then _ else _] => destruct c end.
    - rewrite Zmod.unsigned_of_Z, Z.mod_small by lia; lia.
    - rewrite unsigned_ZeroExtend by lia; cbn [evalExpr].
      match goal with |- context [Zmod.to_Z ?v] => pose proof (bits_unsigned_bound e v ltac:(lia)) end; lia. }
  destruct (clz_val (f + 1) (e + 3) (Zmod.app (Zmod.firstn f (Zmod.firstn (f + e) a))
              (evalExpr (boolBit (Not (Var type Bool (evalExpr (isZero (Var type (Bit e) (Zmod_lastn e (Zmod.firstn (f + e) a))))))))))
              ltac:(lia)) as [k [Hk Hlz]].
  rewrite (sub_eval (e + 3) ltac:(lia)), !evalExpr_Var.
  unfold lz; rewrite Hlz.
  rewrite <- (Zmod.of_Z_unsigned eb), <- Zmod.of_Z_sub.
  rewrite (signed_of_Z_small (e + 3) ltac:(lia)); [lia |].
  replace (e + 3 - 1) with (e + 2) by lia; lia.
Qed.

Section Widen.
  Variable e1 f1 e2 f2 : Z.
  Hypothesis He1 : 2 <= e1.
  Hypothesis Hf1 : 0 <= f1.
  Hypothesis Hee : e1 <= e2.
  Hypothesis Hff : f1 <= f2.
  Hypothesis Hfe2 : f2 + 1 < 2 ^ (e2 - 1).

  Local Abbreviation ew := (Z.max e1 e2 + 3).
  Local Abbreviation ww := (Z.max (f1 + 1) (f2 + 3)).
  Local Abbreviation C := (expOff true e2 - expOff true e1 - 2 ^ (e1 + 2)).

  (* The two exponents. *)
  Definition wx (ex1 : bits (e1 + 3)) : bits (e2 + 3) :=
    evalExpr (Add [ zext (e1 + 3) (e2 + 3) (Xor [ Var type (Bit (e1 + 3)) ex1 ; cst (e1 + 3) (2 ^ (e1 + 2)) ]) ;
                    cst (e2 + 3) C ]).
  Definition pxE (ex1 : bits (e1 + 3)) : LetExpr type (Bit (e2 + 3)) :=
    LetE x1   : Bit ew <- Add [ zext (e1 + 3) ew (Xor [ Var type (Bit (e1 + 3)) ex1 ; cst (e1 + 3) (2 ^ (e1 + 2)) ]) ;
                                cst ew C ] ;
    LetE lo   : Bit ew <- cst ew (fpEmin e2 - (f2 + 4) + expOff true e2) ;
    LetE hi   : Bit ew <- cst ew (fpEmax e2 + 1 + expOff true e2) ;
    LetE below : Bool  <- Slt (#x1) (#lo) ;
    LetE above : Bool  <- Slt (#hi) (#x1) ;
    LetE xc   : Bit ew <- ITE (#below) (#lo) (ITE (#above) (#hi) (#x1)) ;
    RetE (trunc ew (e2 + 3) (#xc)).
  (* The two significands, and the sticky bit. *)
  Definition wtop (sig1 : bits (f1 + 1)) : bits (f2 + 3) :=
    evalExpr (Sll (zext (f1 + 1) (f2 + 3) (Var type (Bit (f1 + 1)) sig1)) (cst (f2 + 3) (f2 + 2 - f1))).
  Definition pwsig (sig1 : bits (f1 + 1)) : bits ww :=
    evalExpr (Sll (zext (f1 + 1) ww (Var type (Bit (f1 + 1)) sig1)) (cst ww (ww - (f1 + 1)))).
  Definition ptop (sig1 : bits (f1 + 1)) : bits (f2 + 3) :=
    evalExpr (trunc ww (f2 + 3) (Srl (Var type (Bit ww) (pwsig sig1)) (cst ww (ww - (f2 + 3))))).
  Definition pst (sig1 : bits (f1 + 1)) : bool :=
    evalExpr (isNotZero (And [ Var type (Bit ww) (pwsig sig1) ; cst ww (2 ^ (ww - (f2 + 3)) - 1) ])).

  Lemma cvtWide_eval : forall (ua : type (FpUnpK e1 f1)),
    evalLetExpr (cvtWideFin e2 f2 type (evalLetExpr (cvtWiden true e1 f1 e2 f2 type ua))) =
    (ua @% "sign" ,, (wx (ua @% "exp") ,, (wtop (ua @% "sig") ,, (false ,,
      (ua @% "nan" ,, (ua @% "snan" ,, (ua @% "inf" ,, (ua @% "zero" ,, tt)))))))).
  Proof. intros; reflexivity. Qed.

  Lemma cvtPre_eval : forall (ua : type (FpUnpK e1 f1)),
    evalLetExpr (cvtPre true e1 f1 e2 f2 type ua) =
    (ua @% "sign" ,, (evalLetExpr (pxE (ua @% "exp")) ,, (ptop (ua @% "sig") ,, (pst (ua @% "sig") ,,
      (ua @% "nan" ,, (ua @% "snan" ,, (ua @% "inf" ,, (ua @% "zero" ,, tt)))))))).
  Proof. intros; reflexivity. Qed.

  Lemma xz_val : forall w (v : bits (e1 + 3)) K, e1 + 3 <= w ->
    evalExpr (Add [zext (e1 + 3) w (Xor [Var type (Bit (e1 + 3)) v; cst (e1 + 3) (2 ^ (e1 + 2))]); cst w K]) =
    Zmod.of_Z _ (Zmod.signed v + 2 ^ (e1 + 2) + K).
  Proof.
    intros w v K Hw.
    assert (Hz : Zmod.to_Z (evalExpr (zext (e1 + 3) w (Xor [Var type (Bit (e1 + 3)) v; cst (e1 + 3) (2 ^ (e1 + 2))])))
                 = Zmod.signed v + 2 ^ (e1 + 2)).
    { rewrite unsigned_zext by lia.
      cbn [evalExpr fold_left map evalXorBinary evalBinary KindCustomInd getDefault].
      rewrite bits_xor_0_l. replace (e1 + 2) with (e1 + 3 - 1) by lia. apply xor_top; lia. }
    change (Zmod.add (Zmod.add Zmod.zero (evalExpr (zext (e1 + 3) w (Xor [Var type (Bit (e1 + 3)) v; cst (e1 + 3) (2 ^ (e1 + 2))]))))
              (Zmod.of_Z (2 ^ w) K) = Zmod.of_Z _ (Zmod.signed v + 2 ^ (e1 + 2) + K)).
    rewrite <- (Zmod.of_Z_unsigned (evalExpr (zext _ _ _))), Hz, <- (Zmod.of_Z_0 (2 ^ w)), <- !Zmod.of_Z_add.
    f_equal; lia.
  Qed.

  Lemma px_wx : forall ex1 : bits (e1 + 3), - (f1 + 1) <= Zmod.signed ex1 <= 2 ^ e1 - 1 ->
    evalLetExpr (pxE ex1) = wx ex1.
  Proof.
    intros ex1 Hx.
    unfold pxE, wx; cbn [evalLetExpr].
    rewrite !xz_val by lia.
    set (X1 := Zmod.of_Z (2 ^ ew) (Zmod.signed ex1 + 2 ^ (e1 + 2) + C)).
    assert (Hp1 : 0 < 2 ^ (e1 - 1)) by (apply Z.pow_pos_nonneg; lia).
    assert (Hp12 : 2 ^ (e1 - 1) <= 2 ^ (e2 - 1)) by (apply Z.pow_le_mono_r; lia).
    assert (Hq1 : 2 ^ e1 = 2 * 2 ^ (e1 - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    assert (Hq2 : 2 ^ e2 = 2 * 2 ^ (e2 - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    assert (Hew : 2 ^ (ew - 1) = 8 * 2 ^ (e2 - 1)).
    { replace (ew - 1) with (3 + (e2 - 1)) by lia; rewrite Z.pow_add_r by lia; reflexivity. }
    assert (HS : Zmod.signed X1 = Zmod.signed ex1 + fpBias e2 - fpBias e1).
    { unfold X1; rewrite (signed_of_Z_small ew ltac:(lia)); unfold expOff, fpBias; lia. }
    assert (Hlo : Zmod.signed (evalExpr (@cst type ew (fpEmin e2 - (f2 + 4) + expOff true e2))) = - f2 - 3).
    { change (Zmod.signed (Zmod.of_Z (2 ^ ew) (fpEmin e2 - (f2 + 4) + expOff true e2)) = - f2 - 3).
      rewrite (signed_of_Z_small ew ltac:(lia)); unfold expOff, fpEmin, fpBias; lia. }
    assert (Hhi : Zmod.signed (evalExpr (@cst type ew (fpEmax e2 + 1 + expOff true e2))) = 2 ^ e2 - 1).
    { change (Zmod.signed (Zmod.of_Z (2 ^ ew) (fpEmax e2 + 1 + expOff true e2)) = 2 ^ e2 - 1).
      rewrite (signed_of_Z_small ew ltac:(lia)); unfold expOff, fpEmax, fpBias; lia. }
    rewrite !slt_eval by lia; rewrite !evalExpr_Var, Hlo, Hhi, HS.
    assert (B1 : (Zmod.signed ex1 + fpBias e2 - fpBias e1 <? - f2 - 3)%Z = false) by (apply Z.ltb_ge; unfold fpBias; lia).
    assert (B2 : (2 ^ e2 - 1 <? Zmod.signed ex1 + fpBias e2 - fpBias e1)%Z = false) by (apply Z.ltb_ge; unfold fpBias; lia).
    rewrite B1, B2.
    change (evalExpr (trunc ew (e2 + 3) (Var type (Bit ew) X1)) = Zmod.of_Z (2 ^ (e2 + 3)) (Zmod.signed ex1 + 2 ^ (e1 + 2) + C)).
    apply Zmod.unsigned_inj; rewrite unsigned_trunc by lia; cbn [evalExpr].
    unfold X1; rewrite !Zmod.unsigned_of_Z.
    replace (2 ^ ew) with (2 ^ (e2 + 3)) by (f_equal; lia).
    apply Z.mod_mod; assert (0 < 2 ^ (e2 + 3)) by (apply Z.pow_pos_nonneg; lia); lia.
  Qed.

  Lemma pwsig_val : forall sig1 : bits (f1 + 1),
    Zmod.to_Z (pwsig sig1) = Zmod.to_Z sig1 * 2 ^ (f2 + 2 - f1).
  Proof.
    intros sig1; unfold pwsig.
    pose proof (bits.unsigned_range sig1 ltac:(lia)) as Hr.
    change (Zmod.to_Z (Zmod.slu (evalExpr (zext (f1 + 1) ww (Var type (Bit (f1 + 1)) sig1)))
                                (Zmod.to_Z (Zmod.of_Z (2 ^ ww) (ww - (f1 + 1))))) = Zmod.to_Z sig1 * 2 ^ (f2 + 2 - f1)).
    assert (Hk : Zmod.to_Z (Zmod.of_Z (2 ^ ww) (ww - (f1 + 1))) = f2 + 2 - f1).
    { rewrite Zmod.unsigned_of_Z, Z.mod_small; [lia |]; split; [lia |].
      apply Z.lt_le_trans with (2 ^ (ww - (f1 + 1))); [apply Z.pow_gt_lin_r; lia | apply Z.pow_le_mono_r; lia]. }
    rewrite Zmod.unsigned_slu, Hk, unsigned_zext by lia; cbn [evalExpr].
    rewrite Z.shiftl_mul_pow2 by lia.
    replace (2 ^ ww) with (2 ^ (f1 + 1) * 2 ^ (f2 + 2 - f1)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (0 < 2 ^ (f2 + 2 - f1)) by (apply Z.pow_pos_nonneg; lia).
    apply Z.mod_small; nia.
  Qed.

  Lemma ptop_wtop : forall sig1 : bits (f1 + 1), ptop sig1 = wtop sig1.
  Proof.
    intros sig1; unfold ptop, wtop.
    pose proof (bits.unsigned_range sig1 ltac:(lia)) as Hr.
    assert (0 < 2 ^ (f2 + 2 - f1)) by (apply Z.pow_pos_nonneg; lia).
    assert (Hpw : 2 ^ (f2 + 3) = 2 ^ (f1 + 1) * 2 ^ (f2 + 2 - f1)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    apply Zmod.unsigned_inj; rewrite unsigned_trunc by lia.
    change (Zmod.unsigned (Zmod.sru (pwsig sig1) (Zmod.to_Z (Zmod.of_Z (2 ^ ww) (ww - (f2 + 3))))) mod 2 ^ (f2 + 3) =
            Zmod.unsigned (Zmod.slu (evalExpr (zext (f1 + 1) (f2 + 3) (Var type (Bit (f1 + 1)) sig1)))
                                    (Zmod.to_Z (Zmod.of_Z (2 ^ (f2 + 3)) (f2 + 2 - f1))))).
    assert (Hk0 : Zmod.to_Z (Zmod.of_Z (2 ^ ww) (ww - (f2 + 3))) = 0).
    { replace (ww - (f2 + 3)) with 0 by lia; rewrite Zmod.unsigned_of_Z; apply Z.mod_0_l.
      assert (0 < 2 ^ ww) by (apply Z.pow_pos_nonneg; lia); lia. }
    assert (Hk : Zmod.to_Z (Zmod.of_Z (2 ^ (f2 + 3)) (f2 + 2 - f1)) = f2 + 2 - f1).
    { rewrite Zmod.unsigned_of_Z; apply Z.mod_small; split; [lia |].
      apply Z.lt_le_trans with (2 ^ (f2 + 2 - f1)); [apply Z.pow_gt_lin_r; lia | apply Z.pow_le_mono_r; lia]. }
    rewrite Zmod.unsigned_sru by (rewrite Hk0; lia); rewrite Hk0, Z.shiftr_0_r, pwsig_val.
    rewrite Zmod.unsigned_slu, Hk, unsigned_zext by lia; cbn [evalExpr].
    rewrite Z.shiftl_mul_pow2 by lia; reflexivity.
  Qed.

  Lemma pst_false : forall sig1 : bits (f1 + 1), pst sig1 = false.
  Proof.
    intros sig1; unfold pst.
    rewrite evalExpr_isNotZero_bits.
    cbn [evalExpr fold_left map evalAndBinary evalBinary KindCustomInd getDefault InvDefault].
    assert (Hc : Zmod.to_Z (evalExpr (@cst type ww (2 ^ (ww - (f2 + 3)) - 1))) = 0).
    { change (Zmod.to_Z (Zmod.of_Z (2 ^ ww) (2 ^ (ww - (f2 + 3)) - 1)) = 0).
      replace (ww - (f2 + 3)) with 0 by lia; rewrite Zmod.unsigned_of_Z; apply Z.mod_0_l.
      assert (0 < 2 ^ ww) by (apply Z.pow_pos_nonneg; lia); lia. }
    rewrite bits.unsigned_and, Hc, Z.land_0_r; reflexivity.
  Qed.

  (* The widened value, rebiased, is the conversion's value before rounding. *)
  Theorem cvtPre_widen : forall (ua : type (FpUnpK e1 f1)),
    - (f1 + 1) <= Zmod.signed (ua @% "exp") <= 2 ^ e1 - 1 ->
    evalLetExpr (cvtWideFin e2 f2 type (evalLetExpr (cvtWiden true e1 f1 e2 f2 type ua))) =
    evalLetExpr (cvtPre true e1 f1 e2 f2 type ua).
  Proof.
    intros ua Hx.
    rewrite cvtWide_eval, cvtPre_eval, (px_wx _ Hx), ptop_wtop, pst_false; reflexivity.
  Qed.
End Widen.

(* For an unpacked operand. *)
Theorem cvtPre_widen_unpack : forall e1 f1 e2 f2, 2 <= e1 -> 0 <= f1 -> f1 + 1 <= 2 ^ (e1 + 2) ->
  e1 <= e2 -> f1 <= f2 -> f2 + 1 < 2 ^ (e2 - 1) ->
  forall a : type (FpBits e1 f1),
  evalLetExpr (cvtWideFin e2 f2 type (evalLetExpr (cvtWiden true e1 f1 e2 f2 type (evalLetExpr (fpUnpack true e1 f1 type a))))) =
  evalLetExpr (cvtPre true e1 f1 e2 f2 type (evalLetExpr (fpUnpack true e1 f1 type a))).
Proof.
  intros e1 f1 e2 f2 He1 Hf1 Hfe1 Hee Hff Hfe2 a.
  apply cvtPre_widen; try assumption.
  apply fpUnpack_exp_rng; lia.
Qed.
