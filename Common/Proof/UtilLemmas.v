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
 * Evaluation lemmas for the helpers of `Util.v` (`UtilLemmas.v`): widths and casts, and
 * - `slt_eval`: the signed comparison `Slt` compares `Zmod.signed` values;
 * - `sub_eval`: `Sub` is `Zmod.sub`;
 * - `clz_val`, `clz_top`, `bitSet_testbit`: leading-zero count and bit test.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Import IntMulProof.
From Common Require Import Util.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope guru_scope.

Lemma positive_cast_refl : forall (n : positive) (P : positive -> Type) (pf : n = n) (v : P n),
  @positive_cast P n n pf v = v.
Proof.
  induction n as [n IH | n IH |]; intros P pf v; cbn;
    [apply (IH (fun p => P (xI p))) | apply (IH (fun p => P (xO p))) | reflexivity].
Qed.

Lemma Z_cast_refl : forall (n : Z) (P : Z -> Type) (pf : n = n) (v : P n), @Z_cast P n n pf v = v.
Proof.
  intros [| n | n] P pf v; cbn;
    [reflexivity | apply (positive_cast_refl n (fun p => P (Zpos p))) | apply (positive_cast_refl n (fun p => P (Zneg p)))].
Qed.

Lemma castBits_refl : forall (ty : Kind -> Type) (n : Z) (pf : n = n) (x : Expr ty (Bit n)),
  castBits pf x = x.
Proof. intros ty n pf x; unfold castBits; apply (Z_cast_refl n (fun n => Expr ty (Bit n))). Qed.

Lemma unsigned_castBits : forall (ni no : Z) (pf : ni = no) (x : Expr type (Bit ni)),
  Zmod.unsigned (evalExpr (castBits pf x)) = Zmod.unsigned (evalExpr x).
Proof. intros ni no pf x; subst no; rewrite castBits_refl; reflexivity. Qed.

Lemma unsigned_cst : forall w v, 0 <= w ->
  Zmod.unsigned (evalExpr (@cst type w v)) = v mod 2 ^ w.
Proof. intros w v Hw; cbn; apply Zmod.unsigned_of_Z. Qed.

Lemma unsigned_zext : forall (i o : Z) (x : Expr type (Bit i)),
  0 <= i <= o ->
  Zmod.unsigned (evalExpr (zext i o x)) = Zmod.unsigned (evalExpr x).
Proof.
  intros i o x Hio; unfold zext.
  rewrite unsigned_castBits.
  cbn [evalExpr ZeroExtend].
  rewrite unsigned_app_arith by lia.
  rewrite Zmod.unsigned_0; lia.
Qed.

Lemma unsigned_trunc : forall (i o : Z) (x : Expr type (Bit i)),
  0 <= o <= i ->
  Zmod.unsigned (evalExpr (trunc i o x)) = Zmod.unsigned (evalExpr x) mod 2 ^ o.
Proof.
  intros i o x Hio; unfold trunc.
  cbn [evalExpr].
  rewrite unsigned_firstn by lia.
  rewrite unsigned_castBits; reflexivity.
Qed.

Lemma bits_unsigned_bound : forall (w : Z) (x : bits w), 0 <= w -> 0 <= Zmod.unsigned x < 2 ^ w.
Proof. intros w x Hw; apply bits.unsigned_range; lia. Qed.

(* `castBits` with symbolic widths blocks evaluation: congruence lemmas. *)
Lemma evalExpr_castBits_congr : forall (ni no : Z) (pf : ni = no) (x y : Expr type (Bit ni)),
  evalExpr x = evalExpr y -> evalExpr (castBits pf x) = evalExpr (castBits pf y).
Proof. intros ni no pf x y H; subst no; rewrite !castBits_refl; exact H. Qed.

Lemma evalExpr_trunc_congr : forall (i o : Z) (x y : Expr type (Bit i)),
  evalExpr x = evalExpr y -> evalExpr (trunc i o x) = evalExpr (trunc i o y).
Proof.
  intros i o x y H; unfold trunc; cbn [evalExpr].
  rewrite (evalExpr_castBits_congr _ _ (trunc_pf i o) x y H); reflexivity.
Qed.

Lemma evalExpr_zext_congr : forall (i o : Z) (x y : Expr type (Bit i)),
  evalExpr x = evalExpr y -> evalExpr (zext i o x) = evalExpr (zext i o y).
Proof.
  intros i o x y H; unfold zext.
  apply evalExpr_castBits_congr; cbn [evalExpr ZeroExtend]; rewrite H; reflexivity.
Qed.

(* A value zero-extended and truncated back is unchanged. *)
Lemma trunc_zext_id : forall (i o : Z) (x : bits i), 0 <= i <= o ->
  evalExpr (trunc o i (Var type (Bit o) (evalExpr (zext i o (Var type (Bit i) x))))) = x.
Proof.
  intros i o x Hio; apply Zmod.unsigned_inj.
  rewrite unsigned_trunc by lia; cbn [evalExpr]; rewrite unsigned_zext by lia; cbn [evalExpr].
  apply Z.mod_small; exact (bits_unsigned_bound i x ltac:(lia)).
Qed.

Lemma unsigned_ZeroExtend : forall (m i : Z) (x : Expr type (Bit i)),
  0 <= i -> 0 <= m ->
  Zmod.unsigned (evalExpr (ZeroExtend m x)) = Zmod.unsigned (evalExpr x).
Proof.
  intros m i x Hi Hm; cbn [evalExpr ZeroExtend].
  rewrite unsigned_app_arith by lia.
  rewrite Zmod.unsigned_0; lia.
Qed.

Lemma evalExpr_Var : forall (k : Kind) (v : type k), evalExpr (Var type k v) = v.
Proof. reflexivity. Qed.

Lemma testbit_ge_pow2 : forall x n, 0 <= x -> 0 <= n -> Z.testbit x n = true -> 2 ^ n <= x.
Proof.
  intros x n Hx Hn Hb.
  destruct (Z_lt_le_dec x (2 ^ n)) as [Hlt | Hge]; [| exact Hge].
  apply Z.testbit_true in Hb; [| exact Hn].
  rewrite Z.div_small in Hb by lia; discriminate.
Qed.

Lemma unsigned_or_pow2_ge : forall (w i : Z) (a : bits w),
  0 <= i < w ->
  2 ^ i <= Zmod.unsigned (Zmod.or a (Zmod.of_Z (2 ^ w) (2 ^ i))).
Proof.
  intros w i a Hi.
  rewrite bits.unsigned_or, Zmod.unsigned_of_Z.
  assert (Hp : 2 ^ i < 2 ^ w) by (apply Z.pow_lt_mono_r; lia).
  rewrite (Z.mod_small (2 ^ i)) by (split; [apply Z.pow_nonneg; lia | exact Hp]).
  pose proof (bits.unsigned_range a ltac:(lia)) as Ha.
  apply testbit_ge_pow2; [apply Z.lor_nonneg; split; [lia | apply Z.pow_nonneg; lia] | lia |].
  rewrite Z.lor_spec, Z.pow2_bits_true by lia; apply orb_true_r.
Qed.

Lemma evalExpr_isNotZero_bits : forall (w : Z) (x : Expr type (Bit w)),
  evalExpr (isNotZero x) = negb (Zmod.unsigned (evalExpr x) =? 0).
Proof.
  intros w x; cbn [evalExpr isNotZero isZero evalNot isEq KindCustomInd getDefault].
  f_equal.
  destruct (Zmod.eqb_spec (evalExpr x) Zmod.zero) as [H | H].
  - rewrite H, Zmod.unsigned_0; reflexivity.
  - symmetry; apply Z.eqb_neq; intros H0; apply H.
    apply Zmod.unsigned_inj; rewrite H0, Zmod.unsigned_0; reflexivity.
Qed.

(* ---------------------------------------------------------------------------
 * SIGNED COMPARISON, SUBTRACTION, LEADING ZEROS, BIT TEST
 * --------------------------------------------------------------------------- *)

Lemma bits_xor_0_l : forall n (x : bits n), Zmod.xor Zmod.zero x = x.
Proof. intros n x; apply Zmod.unsigned_inj; rewrite bits.unsigned_xor, Zmod.unsigned_0; apply Z.lxor_0_l. Qed.

Lemma land_lt_pow2 : forall y n, 0 <= n -> 0 <= y < 2 ^ n -> Z.land y (2 ^ n) = 0.
Proof.
  intros y n Hn Hy; apply Z.bits_inj'; intros i Hi.
  rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec n i) as [-> | _]; [| apply andb_false_r].
  rewrite andb_true_r, <- (Z.mod_small y (2 ^ i)) by lia; apply Z.mod_pow2_bits_high; lia.
Qed.

(* XOR with the top bit adds `2^(w-1)` to the signed value. *)
Lemma xor_top : forall w (x : bits w), 1 <= w ->
  Zmod.to_Z (Zmod.xor x (Zmod.of_Z (2 ^ w) (2 ^ (w - 1)))) = Zmod.signed x + 2 ^ (w - 1).
Proof.
  intros w x Hw.
  assert (Hk : Zmod.to_Z (Zmod.of_Z (2 ^ w) (2 ^ (w - 1))) = 2 ^ (w - 1)).
  { rewrite Zmod.unsigned_of_Z; apply Z.mod_small; split; [lia | apply Z.pow_lt_mono_r; lia]. }
  assert (Hpw : 2 ^ w = 2 * 2 ^ (w - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  pose proof (Zmod.unsigned_range x) as Hr.
  rewrite bits.unsigned_xor, Hk.
  destruct (Z.ltb_spec (Zmod.to_Z x) (2 ^ (w - 1))) as [Hlt | Hge].
  - rewrite Zmod.signed_small by lia.
    rewrite <- Z.add_nocarry_lxor; [reflexivity |].
    apply land_lt_pow2; lia.
  - rewrite Zmod.signed_large by lia.
    set (y := Zmod.to_Z x - 2 ^ (w - 1)).
    assert (Hx : Zmod.to_Z x = Z.lxor y (2 ^ (w - 1))).
    { rewrite <- Z.add_nocarry_lxor by (apply land_lt_pow2; lia). unfold y; lia. }
    rewrite Hx at 1; rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. unfold y; lia.
Qed.

Lemma slt_eval : forall w (a b : Expr type (Bit w)), 1 <= w ->
  evalExpr (Slt a b) = Z.ltb (Zmod.signed (evalExpr a)) (Zmod.signed (evalExpr b)).
Proof.
  intros w a b Hw; unfold Slt, cst; cbn [evalExpr fold_left map evalXorBinary evalBinary KindCustomInd getDefault].
  rewrite !bits_xor_0_l, !xor_top by exact Hw.
  destruct (Z.ltb_spec (Zmod.signed (evalExpr a) + 2 ^ (w - 1)) (Zmod.signed (evalExpr b) + 2 ^ (w - 1)));
  destruct (Z.ltb_spec (Zmod.signed (evalExpr a)) (Zmod.signed (evalExpr b))); lia.
Qed.

(* `Sub a b` is `Add [a; Not b; 1]`; it evaluates to `Zmod.sub`. *)
Lemma add_not : forall w (x : bits w), 0 <= w -> Zmod.add x (Zmod.not x) = Zmod.opp Zmod.one.
Proof.
  intros w x Hw. apply Zmod.unsigned_inj.
  rewrite Zmod.unsigned_add, bits.unsigned_not', Zmod.unsigned_opp, Zmod.unsigned_1, Z.ones_equiv.
  pose proof (Zmod.unsigned_range x).
  assert (0 < 2 ^ w) by lia.
  replace (Zmod.to_Z x + (Z.pred (2 ^ w) - Zmod.to_Z x)) with (- 1 + 1 * 2 ^ w) by lia.
  rewrite Z.mod_add by lia.
  destruct (Z.eq_dec (2 ^ w) 1) as [E | E].
  - rewrite E; reflexivity.
  - rewrite (Z.mod_small 1) by lia; reflexivity.
Qed.

Section SubEval.
  Variable w : Z.
  Hypothesis Hw : 0 <= w.
  Add Ring zringS : (Zmod.ring_theory (2 ^ w)).

  Lemma sub_via_not : forall (x y : Zmod (2 ^ w)),
    Zmod.add (Zmod.add (Zmod.add Zmod.zero x) (Zmod.not y)) Zmod.one = Zmod.sub x y.
  Proof.
    intros x y; pose proof (add_not w y Hw) as H.
    replace (Zmod.not y) with (Zmod.sub (Zmod.add y (Zmod.not y)) y) by ring.
    rewrite H; ring.
  Qed.

  Lemma sub_eval : forall (a b : Expr type (Bit w)),
    evalExpr (Sub a b) = Zmod.sub (evalExpr a) (evalExpr b).
  Proof.
    intros a b; unfold Sub; cbn [evalExpr fold_left map evalBinary evalNot KindCustomInd getDefault].
    exact (sub_via_not _ _).
  Qed.
End SubEval.

(* `clz` is a count in `[0, w]`. *)
Lemma clz_val : forall w m (x : type (Bit w)), 0 <= w ->
  exists k, 0 <= k <= w /\ evalExpr (clz w m x) = Zmod.of_Z _ k.
Proof.
  intros w m x Hw; unfold clz.
  assert (G : forall l (acc : Expr type (Bit m)),
             (exists k, 0 <= k <= w /\ evalExpr acc = Zmod.of_Z _ k) ->
             Forall (fun i => 0 <= i < w) l ->
             exists k, 0 <= k <= w /\
               evalExpr (fold_left (fun acc i => ITE (bitSet x i) (cst m (w - 1 - i)) acc) l acc) = Zmod.of_Z _ k).
  { induction l as [| a l IH]; intros acc Hacc Hl; [exact Hacc |].
    inversion Hl as [| ? ? Ha Hl']; subst; cbn [fold_left]; apply IH; [| exact Hl'].
    cbn [evalExpr]; destruct (evalExpr (bitSet x a)); [exists (w - 1 - a); split; [lia | reflexivity] | exact Hacc]. }
  apply G; [exists w; split; [lia | reflexivity] |].
  apply Forall_forall; intros i Hi; apply in_map_iff in Hi as [n [<- Hn]]; apply in_seq in Hn; lia.
Qed.

(* `bitSet x i` is bit `i` of `x`. *)
Lemma bitSet_testbit : forall w (x : bits w) i, 0 <= i < w ->
  evalExpr (bitSet (ty := type) x i) = Z.testbit (Zmod.to_Z x) i.
Proof.
  intros w x i Hi.
  change (negb (Zmod.eqb (Zmod.and (Zmod.and (Zmod.of_Z (2 ^ w) (-1)) x) (Zmod.of_Z (2 ^ w) (2 ^ i)))
                Zmod.zero) = Z.testbit (Zmod.to_Z x) i).
  set (Y := Zmod.and (Zmod.and (Zmod.of_Z (2 ^ w) (-1)) x) (Zmod.of_Z (2 ^ w) (2 ^ i))).
  pose proof (Zmod.unsigned_range x) as Hv.
  assert (Hpi : 0 < 2 ^ i < 2 ^ w) by (split; [apply Z.pow_pos_nonneg | apply Z.pow_lt_mono_r]; lia).
  assert (HX : Zmod.to_Z Y = Z.land (Zmod.to_Z x) (2 ^ i)).
  { unfold Y; rewrite !bits.unsigned_and, !Zmod.unsigned_of_Z.
    assert (Hm : -1 mod 2 ^ w = Z.ones w)
      by (rewrite Z.ones_equiv; symmetry; apply Z.mod_unique with (-1); lia).
    rewrite Hm, (Z.land_comm (Z.ones w)), Z.land_ones, !Z.mod_small by lia; reflexivity. }
  destruct (Z.testbit (Zmod.to_Z x) i) eqn:Ht.
  - destruct (Zmod.eqb_spec Y Zmod.zero) as [E | E]; [| reflexivity].
    exfalso; apply (f_equal Zmod.to_Z) in E; rewrite HX, Zmod.unsigned_0 in E.
    assert (Z.testbit (Z.land (Zmod.to_Z x) (2 ^ i)) i = true)
      by (rewrite Z.land_spec, Ht, Z.pow2_bits_true by lia; reflexivity).
    rewrite E, Z.bits_0 in H; discriminate.
  - destruct (Zmod.eqb_spec Y Zmod.zero) as [E | E]; [reflexivity |].
    exfalso; apply E, Zmod.unsigned_inj; rewrite HX, Zmod.unsigned_0.
    apply Z.bits_inj'; intros j Hj; rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
    destruct (Z.eqb_spec i j) as [<- | _]; [rewrite Ht |]; apply andb_false_r || reflexivity.
Qed.

(* A value with its top bit set has no leading zeros. *)
Lemma clz_top : forall w m (x : bits w), 1 <= w -> 2 ^ (w - 1) <= Zmod.to_Z x ->
  evalExpr (clz w m x) = Zmod.of_Z _ 0.
Proof.
  intros w m x Hw Hx; unfold clz.
  replace (Z.to_nat w) with (S (Z.to_nat (w - 1))) by lia.
  rewrite seq_S, map_app, fold_left_app; cbn [fold_left map].
  replace (Z.of_nat (0 + Z.to_nat (w - 1))) with (w - 1) by lia.
  cbn [evalExpr]; rewrite bitSet_testbit by lia.
  pose proof (Zmod.unsigned_range x) as Hv.
  assert (Hb : Z.testbit (Zmod.to_Z x) (w - 1) = true).
  { apply Z.testbit_true; [lia |].
    assert (Hpw : 2 ^ w = 2 * 2 ^ (w - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    assert (Hq : Zmod.to_Z x / 2 ^ (w - 1) = 1)
      by (symmetry; apply Z.div_unique with (Zmod.to_Z x - 2 ^ (w - 1)); lia).
    rewrite Hq; reflexivity. }
  rewrite Hb; replace (w - 1 - (w - 1)) with 0 by lia; reflexivity.
Qed.
