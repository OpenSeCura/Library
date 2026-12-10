(*
 * THE TO-INTEGER CONVERSION WITH ONE SHIFTER
 *
 * `fpToIntH_eq`: the hardware conversion `fpToIntH` (`ImplFpuUnits.v`: one right shifter)
 * computes what the core's `fpToInt` computes, on any unpacked operand.  Both hand a shifted
 * value and a sticky bit to the same tail `toIntRound` (`fpToInt_tail`, `fpToIntH_tail`).
 * - If the operand is too large for any integer, the tail saturates whatever it is handed
 *   (`toIntRound_big`).
 * - Otherwise the two shifters give the same value and the same sticky bit (`front_eq`):
 *   the core shifts `sig * 4` left or right by `x - f`; the hardware shifts
 *   `sig * 2^(xlen+3)` right by `xlen + 1 + f - x`.
 * `toIntCoreH_eq` lifts this to the three to-integer operations.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Import IntMulProof.
From Common Require Import Util UtilLemmas.
From Fpu Require Import FpCore ImplFpuUnits FpuUnitsProof ExpShift CvtWidenProof.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope guru_scope.
Local Open Scope string_scope.

Section ToInt.
  Variable e f xlen wlen : Z.

  Local Abbreviation W := (xlen + f + 4).
  Local Abbreviation B := (expOff true e).
  Local Abbreviation XK := (Bit (e + 3)).
  Local Abbreviation WK := (Bit (xlen + f + 4)).
  Local Abbreviation UK := (FpUnpK e f).

  (* --- The values the two conversions hand to the common tail `toIntRound` --- *)

  Definition bigV (xv : bits (e + 3)) : bool := evalExpr (Slt (cst (e + 3) (xlen + 1 + B)) (Var type XK xv)).

  (* The core: left or right shift of `sig * 4`. *)
  Definition shV (xv : bits (e + 3)) : bits (e + 3) := evalExpr (Sub (Var type XK xv) (cst (e + 3) (f + B))).
  Definition shNegV (xv : bits (e + 3)) : bool := evalExpr (Slt (Var type XK (shV xv)) (cst (e + 3) 0)).
  Definition amtR0V (xv : bits (e + 3)) : bits (e + 3) := evalExpr (Neg (Var type XK (shV xv))).
  Definition amtRV (xv : bits (e + 3)) : bits (e + 3) :=
    evalExpr (ITE (Ult (Var type XK (amtR0V xv)) (cst (e + 3) W)) (Var type XK (amtR0V xv)) (cst (e + 3) W)).
  Definition baseV (sig : bits (f + 1)) : bits W :=
    evalExpr (Sll (zext (f + 1) W (Var type (Bit (f + 1)) sig)) (cst W 2)).
  Definition nnV (xv : bits (e + 3)) (sig : bits (f + 1)) : bits W :=
    evalExpr (ITE (Var type Bool (shNegV xv)) (Srl (Var type WK (baseV sig)) (Var type XK (amtRV xv)))
                  (ITE (Var type Bool (bigV xv)) (cst W 0) (Sll (Var type WK (baseV sig)) (Var type XK (shV xv))))).
  Definition stkV (xv : bits (e + 3)) (sig : bits (f + 1)) : bool :=
    evalExpr (And [ Var type Bool (shNegV xv) ;
                    isNotZero (And [ Var type WK (baseV sig) ; Not (Sll (cst W (-1)) (Var type XK (amtRV xv))) ]) ]).

  (* The hardware: one right shift of `sig * 2^(xlen+3)`. *)
  Definition amt0H (xv : bits (e + 3)) : bits (e + 3) := evalExpr (Sub (cst (e + 3) (xlen + 1 + f + B)) (Var type XK xv)).
  Definition amtH (xv : bits (e + 3)) : bits (e + 3) :=
    evalExpr (ITE (Ult (Var type XK (amt0H xv)) (cst (e + 3) W)) (Var type XK (amt0H xv)) (cst (e + 3) W)).
  Definition topH (sig : bits (f + 1)) : bits W :=
    evalExpr (Sll (zext (f + 1) W (Var type (Bit (f + 1)) sig)) (cst W (xlen + 3))).
  Definition nnH (xv : bits (e + 3)) (sig : bits (f + 1)) : bits W :=
    evalExpr (Srl (Var type WK (topH sig)) (Var type XK (amtH xv))).
  Definition stkH (xv : bits (e + 3)) (sig : bits (f + 1)) : bool :=
    evalExpr (isNotZero (And [ Var type WK (topH sig) ; Not (Sll (cst W (-1)) (Var type XK (amtH xv))) ])).

  Lemma fpToInt_tail : forall rm sg w (ua : type UK),
    evalLetExpr (fpToInt true e f xlen wlen type rm sg w ua) =
    evalLetExpr (toIntRound e f xlen wlen type rm sg w ua (bigV (ua @% "exp"))
                   (nnV (ua @% "exp") (ua @% "sig")) (stkV (ua @% "exp") (ua @% "sig"))).
  Proof. intros; unfold fpToInt, toIntRound; cbn [evalLetExpr]; reflexivity. Qed.

  Lemma fpToIntH_tail : forall rm sg w (ua : type UK),
    evalLetExpr (fpToIntH e f xlen wlen type rm sg w ua) =
    evalLetExpr (toIntRound e f xlen wlen type rm sg w ua (bigV (ua @% "exp"))
                   (nnH (ua @% "exp") (ua @% "sig")) (stkH (ua @% "exp") (ua @% "sig"))).
  Proof. intros; reflexivity. Qed.

  (* Too large: the tail saturates, whatever the shifted value. *)
  Lemma toIntRound_big : forall rm sg w (ua : type UK) nn stk nn' stk',
    evalLetExpr (toIntRound e f xlen wlen type rm sg w ua true nn stk) =
    evalLetExpr (toIntRound e f xlen wlen type rm sg w ua true nn' stk').
  Proof.
    intros rm sg w ua nn stk nn' stk'.
    destruct ua as [s0 [z0 [i0 [n0 [sn0 [xv [sig []]]]]]]].
    destruct z0; reflexivity.
  Qed.

  (* ---------------------------------------------------------------------------
   * The two shifters agree when the operand is not too large
   * --------------------------------------------------------------------------- *)

  Hypothesis He : 2 <= e.
  Hypothesis Hf : 0 <= f.
  Hypothesis Hx : 0 <= xlen.
  Hypothesis Hfe : f + 1 < 2 ^ (e - 1).
  Hypothesis Hxe : xlen + 4 <= 7 * 2 ^ (e - 1).

  Local Ltac pw :=
    assert (HP : 0 < 2 ^ (e - 1)) by (apply Z.pow_pos_nonneg; lia);
    assert (P2 : 2 ^ (e + 2) = 8 * 2 ^ (e - 1)) by (replace (e + 2) with ((e - 1) + 3) by lia; rewrite Z.pow_add_r by lia; lia);
    assert (P3 : 2 ^ (e + 3) = 16 * 2 ^ (e - 1)) by (replace (e + 3) with ((e - 1) + 4) by lia; rewrite Z.pow_add_r by lia; lia);
    assert (PE : 2 ^ e = 2 * 2 ^ (e - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia);
    assert (PB : B = 2 ^ (e - 1) - 1) by reflexivity.

  Lemma tzOf : forall w z, 0 <= w -> 0 <= z < 2 ^ w -> Zmod.to_Z (Zmod.of_Z (2 ^ w) z) = z.
  Proof. intros w z Hw Hz; rewrite Zmod.unsigned_of_Z; apply Z.mod_small; exact Hz. Qed.

  Lemma tzSru : forall w (a : bits w) n, 0 <= w -> 0 <= n -> Zmod.to_Z (Zmod.sru a n) = Zmod.to_Z a / 2 ^ n.
  Proof.
    intros w a n Hw Hn; unfold Zmod.sru; rewrite Zmod.unsigned_of_Z, Z.shiftr_div_pow2 by lia.
    pose proof (bits.unsigned_range a Hw).
    assert (H1 : 1 <= 2 ^ n) by (pose proof (Z.pow_pos_nonneg 2 n); lia).
    assert (H2 : Zmod.to_Z a / 2 ^ n <= Zmod.to_Z a) by (apply Z.div_le_upper_bound; nia).
    apply Z.mod_small; split; [apply Z.div_pos; lia | lia].
  Qed.

  (* `not (-1 << k)` keeps the low `k` bits. *)
  Lemma tzLowmask : forall w (a : bits w) k, 0 <= k <= w ->
    Zmod.to_Z (Zmod.and a (Zmod.not (Zmod.slu (Zmod.of_Z (2 ^ w) (-1)) k))) = Zmod.to_Z a mod 2 ^ k.
  Proof.
    intros w a k Hk.
    rewrite bits.unsigned_and, bits.unsigned_not, bits.unsigned_slu, <- (Z.land_ones (Zmod.to_Z a) k) by lia.
    apply f_equal. apply Z.bits_inj'; intros i Hi.
    assert (Hm : -1 mod 2 ^ w = Z.ones w)
      by (rewrite Z.ones_equiv; symmetry; apply Z.mod_unique with (-1); pose proof (Z.pow_pos_nonneg 2 w); lia).
    rewrite Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec i w) as [Hiw | Hiw].
    - rewrite Z.mod_pow2_bits_low by lia.
      rewrite Zmod.unsigned_of_Z.
      destruct (Z.ltb_spec i k) as [Hik | Hik].
      + rewrite Z.shiftl_spec_low by lia; reflexivity.
      + rewrite Z.shiftl_spec by lia.
        rewrite Hm, Z.testbit_ones_nonneg by lia.
        destruct (Z.ltb_spec (i - k) w); [reflexivity | lia].
    - destruct (Z.ltb_spec i k); [lia | reflexivity].
  Qed.

  (* Exponent arithmetic, on signed values. *)
  Lemma subR : forall (x : bits (e + 3)) c,
    evalExpr (Sub (Var type XK x) (cst (e + 3) c)) = Zmod.of_Z _ (Zmod.signed x - c).
  Proof.
    intros x c; rewrite (sub_eval (e + 3) ltac:(lia)); cbn [evalExpr cst].
    rewrite <- (Zmod.of_Z_signed x) at 1; rewrite <- Zmod.of_Z_sub; reflexivity.
  Qed.

  Lemma subL : forall (x : bits (e + 3)) c,
    evalExpr (Sub (cst (e + 3) c) (Var type XK x)) = Zmod.of_Z _ (c - Zmod.signed x).
  Proof.
    intros x c; rewrite (sub_eval (e + 3) ltac:(lia)); cbn [evalExpr cst].
    rewrite <- (Zmod.of_Z_signed x) at 1; rewrite <- Zmod.of_Z_sub; reflexivity.
  Qed.

  Lemma negOf : forall z, evalExpr (Neg (Var type XK (Zmod.of_Z (2 ^ (e + 3)) z))) = Zmod.of_Z _ (- z).
  Proof.
    intros z; change (evalExpr (Neg (Var type XK (Zmod.of_Z (2 ^ (e + 3)) z)))) with
      (evalExpr (Sub (cst (e + 3) 0) (Var type XK (Zmod.of_Z (2 ^ (e + 3)) z)))) || idtac.
    apply Zmod.unsigned_inj.
    cbn [Neg evalExpr fold_left map].
    change (evalNot (k := Bit (e + 3)) (Zmod.of_Z (2 ^ (e + 3)) z)) with (Zmod.not (Zmod.of_Z (2 ^ (e + 3)) z)).
    assert (0 < 2 ^ (e + 3)) by (apply Z.pow_pos_nonneg; lia).
    rewrite Zmod.add_0_l, Zmod.unsigned_add, bits.unsigned_not', Zmod.unsigned_1, Z.add_mod_idemp_r by lia.
    rewrite Z.ones_equiv, !Zmod.unsigned_of_Z.
    replace (Z.pred (2 ^ (e + 3)) - z mod 2 ^ (e + 3) + 1) with (- (z mod 2 ^ (e + 3)) + 1 * 2 ^ (e + 3)) by lia.
    rewrite Z.mod_add by lia.
    rewrite <- (Z.sub_0_l (z mod _)), Zminus_mod_idemp_r; reflexivity.
  Qed.

  Lemma clampV : forall a : bits (e + 3),
    Zmod.to_Z (evalExpr (ITE (Ult (Var type XK a) (cst (e + 3) W)) (Var type XK a) (cst (e + 3) W))) = Z.min (Zmod.to_Z a) W.
  Proof.
    intros a; pw; cbn [evalExpr].
    change (evalExpr (@cst type (e + 3) W)) with (Zmod.of_Z (2 ^ (e + 3)) W).
    rewrite (tzOf (e + 3) W) by lia.
    destruct (Z.ltb_spec (Zmod.unsigned a) W); [lia | rewrite (tzOf (e + 3) W) by lia; lia].
  Qed.

  Lemma maskV : forall (a : bits W) (k : bits (e + 3)), Zmod.to_Z k <= W ->
    evalExpr (isNotZero (And [ Var type WK a ; Not (Sll (cst W (-1)) (Var type XK k)) ])) =
    negb (Zmod.to_Z a mod 2 ^ Zmod.to_Z k =? 0)%Z.
  Proof.
    intros a k Hk; rewrite evalExpr_isNotZero_bits; do 2 f_equal.
    cbn [evalExpr fold_left map evalAndBinary evalBinary KindCustomInd getDefault InvDefault evalNot].
    pose proof (Zmod.unsigned_range k).
    rewrite unsigned_and_m1_l by lia.
    apply tzLowmask; lia.
  Qed.

  Lemma baseV_val : forall sig : bits (f + 1), Zmod.to_Z (baseV sig) = 4 * Zmod.to_Z sig.
  Proof.
    intros sig; pose proof (bits.unsigned_range sig ltac:(lia)) as Hr.
    unfold baseV; cbn [evalExpr]; rewrite bits.unsigned_slu, unsigned_zext by lia; cbn [evalExpr cst].
    assert (P : 2 ^ W = 2 ^ (f + 1) * 2 ^ (xlen + 3)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (8 <= 2 ^ (xlen + 3)) by (change 8 with (2 ^ 3); apply Z.pow_le_mono_r; lia).
    rewrite (tzOf W 2) by nia.
    rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 2) with 4; rewrite Z.mod_small by nia; lia.
  Qed.

  Lemma topH_val : forall sig : bits (f + 1), Zmod.to_Z (topH sig) = Zmod.to_Z sig * 2 ^ (xlen + 3).
  Proof.
    intros sig; pose proof (bits.unsigned_range sig ltac:(lia)) as Hr.
    unfold topH; cbn [evalExpr]; rewrite bits.unsigned_slu, unsigned_zext by lia; cbn [evalExpr cst].
    assert (P : 2 ^ W = 2 ^ (f + 1) * 2 ^ (xlen + 3)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (0 < 2 ^ (xlen + 3)) by (apply Z.pow_pos_nonneg; lia).
    assert (xlen + 3 < 2 ^ (xlen + 3)) by (apply Z.pow_gt_lin_r; lia).
    assert (0 < 2 ^ (f + 1)) by (apply Z.pow_pos_nonneg; lia).
    rewrite (tzOf W (xlen + 3)) by nia.
    rewrite Z.shiftl_mul_pow2 by lia; apply Z.mod_small; nia.
  Qed.

  (* Pure arithmetic of the two shifts. *)
  Lemma div_shift : forall S c d, 0 <= c -> 0 <= d -> (S * 2 ^ (c + 2)) / 2 ^ (c + d) = (4 * S) / 2 ^ d.
  Proof.
    intros S c d Hc Hd; rewrite !Z.pow_add_r by lia; change (2 ^ 2) with 4.
    replace (S * (2 ^ c * 4)) with ((4 * S) * 2 ^ c) by ring.
    replace (2 ^ c * 2 ^ d) with (2 ^ d * 2 ^ c) by ring.
    apply Z.div_mul_cancel_r; apply Z.pow_nonzero; lia.
  Qed.

  Lemma mod_shift : forall S c d, 0 <= c -> 0 <= d -> (S * 2 ^ (c + 2)) mod 2 ^ (c + d) = ((4 * S) mod 2 ^ d) * 2 ^ c.
  Proof.
    intros S c d Hc Hd; rewrite !Z.pow_add_r by lia; change (2 ^ 2) with 4.
    replace (S * (2 ^ c * 4)) with ((4 * S) * 2 ^ c) by ring.
    replace (2 ^ c * 2 ^ d) with (2 ^ d * 2 ^ c) by ring.
    apply Z.mul_mod_distr_r; apply Z.pow_nonzero; lia.
  Qed.

  Lemma front_eq : forall (xv : bits (e + 3)) (sig : bits (f + 1)),
    - (f + 1) <= Zmod.signed xv <= 2 ^ e - 1 -> 2 ^ f <= Zmod.to_Z sig ->
    bigV xv = false ->
    nnV xv sig = nnH xv sig /\ stkV xv sig = stkH xv sig.
  Proof.
    intros xv sig Hv Hs Hbig; pw.
    pose proof (bits.unsigned_range sig ltac:(lia)) as Hsr.
    set (v := Zmod.signed xv) in *; set (S := Zmod.to_Z sig) in *.
    assert (Pf1 : 2 ^ (f + 1) = 2 * 2 ^ f) by (rewrite Z.pow_add_r by lia; lia).
    assert (Pf : 0 < 2 ^ f) by (apply Z.pow_pos_nonneg; lia).
    assert (PW : 2 ^ W = 2 ^ (f + 1) * 2 ^ (xlen + 3)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Px3 : 0 < 2 ^ (xlen + 3)) by (apply Z.pow_pos_nonneg; lia).
    (* not too large *)
    assert (Hb : v <= xlen + 1 + B).
    { unfold bigV in Hbig; rewrite slt_eval in Hbig by lia; rewrite evalExpr_Var in Hbig.
      change (evalExpr (@cst type (e + 3) (xlen + 1 + B))) with (Zmod.of_Z (2 ^ (e + 3)) (xlen + 1 + B)) in Hbig.
      rewrite (signed_of_Z_small (e + 3) ltac:(lia)) in Hbig by (replace (e + 3 - 1) with (e + 2) by lia; lia).
      apply Z.ltb_ge in Hbig; exact Hbig. }
    (* the hardware's shift amount *)
    set (A := xlen + 1 + f + B - v).
    assert (HA0 : Zmod.to_Z (amt0H xv) = A).
    { unfold amt0H; rewrite subL; fold v; apply tzOf; [lia | unfold A; lia]. }
    assert (HAm : Zmod.to_Z (amtH xv) = Z.min A W) by (unfold amtH; rewrite clampV, HA0; reflexivity).
    assert (HnnH : Zmod.to_Z (nnH xv sig) = (S * 2 ^ (xlen + 3)) / 2 ^ (Z.min A W)).
    { unfold nnH; cbn [evalExpr]; rewrite tzSru by lia; rewrite HAm, topH_val; reflexivity. }
    assert (HstH : stkH xv sig = negb ((S * 2 ^ (xlen + 3)) mod 2 ^ (Z.min A W) =? 0)%Z).
    { unfold stkH; rewrite maskV by (rewrite HAm; lia); rewrite HAm, topH_val; reflexivity. }
    (* the core's shift *)
    assert (Hsh : shV xv = Zmod.of_Z _ (v - (f + B))) by (unfold shV; rewrite subR; reflexivity).
    assert (HsN : shNegV xv = (v - (f + B) <? 0)%Z).
    { unfold shNegV; rewrite slt_eval by lia; rewrite !evalExpr_Var, Hsh.
      change (evalExpr (@cst type (e + 3) 0)) with (Zmod.of_Z (2 ^ (e + 3)) 0).
      rewrite !(signed_of_Z_small (e + 3) ltac:(lia)) by (replace (e + 3 - 1) with (e + 2) by lia; lia).
      reflexivity. }
    destruct (Z.ltb_spec (v - (f + B)) 0) as [Hneg | Hpos].
    - (* right shift in the core *)
      set (d := f + B - v).
      assert (HR0 : Zmod.to_Z (amtR0V xv) = d).
      { unfold amtR0V; rewrite Hsh, negOf, tzOf by (unfold d; lia); unfold d; lia. }
      assert (HRm : Zmod.to_Z (amtRV xv) = Z.min d W) by (unfold amtRV; rewrite clampV, HR0; reflexivity).
      assert (HAd : A = (xlen + 1) + d) by (unfold A, d; lia).
      assert (Hd0 : 0 < d) by (unfold d; lia).
      assert (HnnV : Zmod.to_Z (nnV xv sig) = (4 * S) / 2 ^ (Z.min d W)).
      { unfold nnV; rewrite HsN; cbn [evalExpr]; rewrite tzSru by lia; rewrite HRm, baseV_val; reflexivity. }
      assert (HstV : stkV xv sig = negb ((4 * S) mod 2 ^ (Z.min d W) =? 0)%Z).
      { change (stkV xv sig) with
          (shNegV xv && evalExpr (isNotZero (And [ Var type WK (baseV sig) ; Not (Sll (cst W (-1)) (Var type XK (amtRV xv))) ]))).
        rewrite HsN, maskV by (rewrite HRm; lia); rewrite HRm, baseV_val; reflexivity. }
      assert (Pf3 : 2 ^ (f + 3) = 8 * 2 ^ f) by (rewrite Z.pow_add_r by lia; change (2 ^ 3) with 8; lia).
      replace (xlen + 3) with ((xlen + 1) + 2) in HnnH, HstH by lia.
      destruct (Z.le_gt_cases d (f + 3)) as [Hle | Hgt].
      + rewrite (Z.min_l d W) in HnnV, HstV by lia.
        rewrite (Z.min_l A W), HAd in HnnH, HstH by lia.
        rewrite div_shift in HnnH by lia; rewrite mod_shift in HstH by lia.
        split; [apply Zmod.unsigned_inj; rewrite HnnV, HnnH; reflexivity |].
        rewrite HstV, HstH; f_equal.
        assert (0 < 2 ^ (xlen + 1)) by (apply Z.pow_pos_nonneg; lia).
        destruct (Z.eqb_spec ((4 * S) mod 2 ^ d) 0) as [E | E]; [rewrite E; reflexivity |].
        symmetry; apply Z.eqb_neq; nia.
      + assert (Hm1 : 2 ^ (f + 3) <= 2 ^ (Z.min d W)) by (apply Z.pow_le_mono_r; lia).
        rewrite (Z.min_r A W) in HnnH, HstH by lia.
        replace (xlen + 1 + 2) with (xlen + 3) in HnnH, HstH by lia.
        rewrite Z.div_small in HnnV by lia; rewrite Z.div_small in HnnH by nia.
        rewrite Z.mod_small in HstV by lia; rewrite Z.mod_small in HstH by nia.
        split; [apply Zmod.unsigned_inj; rewrite HnnV, HnnH; reflexivity |].
        rewrite HstV, HstH; f_equal.
        rewrite (proj2 (Z.eqb_neq (4 * S) 0)) by lia.
        symmetry; apply Z.eqb_neq; nia.
    - (* left shift in the core *)
      set (k := v - (f + B)) in *.
      assert (Hk : 0 <= k <= xlen + 1 - f) by (unfold k; lia).
      assert (HAk : A = xlen + 1 - k) by (unfold A, k; lia).
      assert (Hshz : Zmod.to_Z (shV xv) = k) by (rewrite Hsh; apply tzOf; lia).
      assert (Pk : 2 ^ (xlen + 3) = 2 ^ (k + 2) * 2 ^ A) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
      assert (Pk2 : 2 ^ (k + 2) = 4 * 2 ^ k) by (rewrite Z.pow_add_r by lia; change (2 ^ 2) with 4; lia).
      assert (PA : 0 < 2 ^ A) by (apply Z.pow_pos_nonneg; lia).
      assert (Pk0 : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
      rewrite (Z.min_l A W) in HnnH, HstH by lia.
      rewrite Pk, Z.mul_assoc in HnnH, HstH.
      rewrite Z.div_mul in HnnH by lia; rewrite Z.mod_mul in HstH by lia.
      split.
      + apply Zmod.unsigned_inj; rewrite HnnH.
        unfold nnV; rewrite HsN, Hbig; cbn [evalExpr].
        rewrite bits.unsigned_slu, Hshz, baseV_val, Z.shiftl_mul_pow2 by lia.
        assert (Pw : 2 ^ (f + 1) * (4 * 2 ^ k) <= 2 ^ W).
        { replace (4 * 2 ^ k) with (2 ^ (k + 2)) by lia; rewrite <- Z.pow_add_r by lia; apply Z.pow_le_mono_r; lia. }
        rewrite Z.mod_small by nia; lia.
      + rewrite HstH.
        change (stkV xv sig) with
          (shNegV xv && evalExpr (isNotZero (And [ Var type WK (baseV sig) ; Not (Sll (cst W (-1)) (Var type XK (amtRV xv))) ]))).
        rewrite HsN; reflexivity.
  Qed.

  (* The hardware conversion is the core's, on an unpacked operand. *)
  Theorem fpToIntH_eq : forall rm sg w (a : type (FpBits e f)),
    evalLetExpr (fpToIntH e f xlen wlen type rm sg w (evalLetExpr (fpUnpack true e f type a))) =
    evalLetExpr (fpToInt true e f xlen wlen type rm sg w (evalLetExpr (fpUnpack true e f type a))).
  Proof.
    intros rm sg w a; pw.
    set (ua := evalLetExpr (fpUnpack true e f type a)).
    rewrite fpToIntH_tail, fpToInt_tail.
    destruct (bigV (ua @% "exp")) eqn:Hbig; [apply toIntRound_big |].
    destruct (front_eq (ua @% "exp") (ua @% "sig")) as [-> ->]; [| | exact Hbig | reflexivity].
    - apply fpUnpack_exp_rng; lia.
    - apply fpUnpack_sig_ge; lia.
  Qed.

  Theorem toIntCoreH_eq : forall op rm (a b : type (FpBits e f)),
    evalLetExpr (toIntCoreH e f xlen wlen type op rm a b (evalLetExpr (fpUnpack true e f type a)) (evalLetExpr (fpUnpack true e f type b))) =
    evalLetExpr (toIntCore true e f xlen wlen type op rm a b (evalLetExpr (fpUnpack true e f type a)) (evalLetExpr (fpUnpack true e f type b))).
  Proof.
    intros op rm a b; unfold toIntCoreH, toIntCore; cbn [evalLetExpr].
    rewrite fpToIntH_eq; reflexivity.
  Qed.
End ToInt.
