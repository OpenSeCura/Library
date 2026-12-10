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
 * Bit-vector facts for exponent offsets (`ExpShift.v`).
 *
 * The biased and the unbiased exponent models of `FpCore.v` differ by a constant offset on the
 * `w`-bit internal exponents.  This file proves what the equivalence needs about that offset:
 * - `signed_shift`: adding an offset does not wrap when the result stays in the signed range;
 * - the shift is invisible to differences, equalities and (in range) signed comparisons.
 * The generic facts about `Slt`, `Sub`, `clz` and `bitSet` are in `Common`'s `UtilLemmas.v`,
 * re-exported here.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Export Util UtilLemmas.

Import ListNotations.
Local Open Scope Z_scope.

(* ---------------------------------------------------------------------------
 * SHIFTED VALUES
 * --------------------------------------------------------------------------- *)

Section Shift.
  Variable w : Z.
  Hypothesis Hw : 1 <= w.
  Variable B : Z.
  Hypothesis HB : 0 <= B < 2 ^ (w - 1).

  Local Abbreviation bw := (bits w).

  Add Ring zring : (Zmod.ring_theory (2 ^ w)).

  Definition shiftV (x : bw) : bw := Zmod.add x (Zmod.of_Z _ B).

  (* In range: the signed value and its shift both fit. *)
  Definition InRange (x : bw) : Prop := - 2 ^ (w - 1) <= Zmod.signed x /\ Zmod.signed x + B < 2 ^ (w - 1).

  Lemma pow_w : 2 ^ w = 2 * 2 ^ (w - 1).
  Proof. rewrite <- Z.pow_succ_r by lia; f_equal; lia. Qed.

  Lemma signed_of_Z_small : forall z, - 2 ^ (w - 1) <= z < 2 ^ (w - 1) -> Zmod.signed (Zmod.of_Z (2 ^ w) z) = z.
  Proof.
    intros z Hz; rewrite Zmod.signed_of_Z; apply Z.smod_pow2_small; [lia |]; pose proof pow_w; lia.
  Qed.

  Lemma signed_shift : forall x, InRange x -> Zmod.signed (shiftV x) = Zmod.signed x + B.
  Proof.
    intros x [H1 H2]; unfold shiftV.
    rewrite Zmod.signed_add, signed_of_Z_small by lia.
    apply Z.smod_pow2_small; [lia |]; pose proof pow_w; lia.
  Qed.

  Lemma shift_sub : forall x y, Zmod.sub (shiftV x) (shiftV y) = Zmod.sub x y.
  Proof.
    intros x y; unfold shiftV; ring.
  Qed.

  Lemma shift_sub_r : forall x y, Zmod.sub (shiftV x) y = shiftV (Zmod.sub x y).
  Proof.
    intros x y; unfold shiftV; ring.
  Qed.

  Lemma shift_inj : forall x y, shiftV x = shiftV y -> x = y.
  Proof.
    intros x y H; pose proof (f_equal (fun v => Zmod.sub v (Zmod.of_Z _ B)) H) as H'; cbv beta in H'.
    unfold shiftV in H'.
    replace x with (Zmod.sub (Zmod.add x (Zmod.of_Z (2 ^ w) B)) (Zmod.of_Z (2 ^ w) B)) by ring.
    rewrite H'; ring.
  Qed.

  Lemma shift_eqb : forall x y, Zmod.eqb (shiftV x) (shiftV y) = Zmod.eqb x y.
  Proof.
    intros x y; destruct (Zmod.eqb_spec x y) as [-> | Hne]; [apply Zmod.eqb_refl |].
    destruct (Zmod.eqb_spec (shiftV x) (shiftV y)) as [He | _]; [exfalso; exact (Hne (shift_inj _ _ He)) | reflexivity].
  Qed.

  Lemma slt_shift : forall x y, InRange x -> InRange y ->
    Z.ltb (Zmod.signed (shiftV x)) (Zmod.signed (shiftV y)) = Z.ltb (Zmod.signed x) (Zmod.signed y).
  Proof.
    intros x y Hx Hy; rewrite !signed_shift by assumption.
    destruct (Z.ltb_spec (Zmod.signed x + B) (Zmod.signed y + B)); destruct (Z.ltb_spec (Zmod.signed x) (Zmod.signed y)); lia.
  Qed.

  (* Constants: the shifted constant is the constant plus the offset. *)
  Lemma shift_of_Z : forall c, shiftV (Zmod.of_Z _ c) = Zmod.of_Z _ (c + B).
  Proof.
    intros c; unfold shiftV; apply Zmod.unsigned_inj.
    rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z, Zplus_mod_idemp_l, Zplus_mod_idemp_r; reflexivity.
  Qed.

  Lemma InRange_of_Z : forall c, - 2 ^ (w - 1) <= c -> c + B < 2 ^ (w - 1) -> InRange (Zmod.of_Z _ c).
  Proof. intros c H1 H2; unfold InRange; rewrite signed_of_Z_small by lia; lia. Qed.
End Shift.
