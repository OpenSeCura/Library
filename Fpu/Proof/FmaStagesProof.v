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
 * The two finish stages of the FMA unit compute its finish (`FmaStagesProof.v`).
 *
 * `addPre` / `mulPre` / `fmaPre` followed by `postRound` are `addCore` / `mulFinish` /
 * `fmaFinish` (`addPre_post`, `mulPre_post`, `fmaPre_post`), and
 *   `fmaStage2 (fmaStage1 info prod) = fmaFinishCore info prod`   (`fmaStages_eq`),
 * for either exponent mode.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Common Require Import Util UtilLemmas.
From Fpu Require Import FpCore.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope guru_scope.

Section FmaStages.
  Variable bm : bool.
  Variable e f : Z.
  Hypothesis H_f : 0 <= f.

  Local Abbreviation FB := (FpBits e f).
  Local Abbreviation UK := (FpUnpK e f).
  Local Abbreviation OK := (FpOutK e f).

  Ltac destr_unp u :=
    destruct u as [?sg [?zr [?inf [?nan [?snan [?ex [?sig []]]]]]]].

  (* --- Each operation: everything before `normRound`, then the rest --- *)

  Lemma addPre_post : forall rm a b (ua ub : type UK),
    evalLetExpr (postRound bm e f type (f + 5) rm (evalLetExpr (addPre e f type rm a b ua ub))) =
    evalLetExpr (addCore bm e f type rm a b ua ub).
  Proof.
    intros rm a b ua ub; destr_unp ua; destr_unp ub.
    destruct nan; [timeout 30 reflexivity |].
    destruct nan0; [timeout 30 reflexivity |].
    destruct inf; [timeout 30 reflexivity |].
    destruct inf0; [timeout 30 reflexivity |].
    destruct zr; [timeout 30 reflexivity |].
    destruct zr0; timeout 30 reflexivity.
  Qed.

  Lemma mulPre_post : forall rm (ua ub : type UK) prod,
    evalLetExpr (postRound bm e f type (2 * f + 2) rm (evalLetExpr (mulPre bm e f type rm ua ub prod))) =
    evalLetExpr (mulFinish bm e f type rm ua ub prod).
  Proof.
    intros rm ua ub prod; destr_unp ua; destr_unp ub.
    destruct nan; [timeout 30 reflexivity |].
    destruct nan0; [timeout 30 reflexivity |].
    destruct inf; [timeout 30 reflexivity |].
    destruct inf0; [timeout 30 reflexivity |].
    destruct zr; [timeout 30 reflexivity |].
    destruct zr0; timeout 30 reflexivity.
  Qed.

  Lemma fmaPre_post : forall rm c (ua ub uc : type UK) negP prod,
    evalLetExpr (postRound bm e f type (2 * f + 6) rm (evalLetExpr (fmaPre bm e f type rm c ua ub uc negP prod))) =
    evalLetExpr (fmaFinish bm e f type rm c ua ub uc negP prod).
  Proof.
    intros rm c ua ub uc negP prod; destr_unp ua; destr_unp ub; destr_unp uc.
    destruct nan; [timeout 30 reflexivity |].
    destruct nan0; [timeout 30 reflexivity |].
    destruct nan1; [timeout 30 reflexivity |].
    destruct inf; [timeout 30 reflexivity |].
    destruct inf0; [timeout 30 reflexivity |].
    destruct inf1; [timeout 30 reflexivity |].
    destruct zr; [timeout 30 reflexivity |].
    destruct zr0; timeout 30 reflexivity.
  Qed.
  (* --- The narrower windows sit in the low bits of the wide one --- *)

  Lemma trunc_zext : forall (W : Z) (x : bits W), 0 <= W <= 2 * f + 6 ->
    evalExpr (trunc (2 * f + 6) W (Var type (Bit (2 * f + 6)) (evalExpr (zext W (2 * f + 6) (Var type (Bit W) x))))) = x.
  Proof.
    intros W x HW; apply Zmod.unsigned_inj.
    rewrite unsigned_trunc by lia; cbn [evalExpr]; rewrite unsigned_zext by lia; cbn [evalExpr].
    apply Z.mod_small; exact (bits_unsigned_bound W x ltac:(lia)).
  Qed.

  Lemma narrow_widen : forall (W : Z) (p : type (RndPreK e f W)), 0 <= W <= 2 * f + 6 ->
    evalExpr (narrowPre e f type W (evalExpr (widenPre e f type W p))) = p.
  Proof.
    intros W [s [x [sig [st [sp [so []]]]]]] HW.
    unfold narrowPre, widenPre.
    Local Opaque trunc zext.
    cbn.
    match goal with |- context [evalExpr (trunc ?i ?o ?y)] =>
      replace (evalExpr (trunc i o y)) with sig; [reflexivity |] end.
    symmetry; etransitivity; [| apply (trunc_zext W sig HW)].
    apply evalExpr_trunc_congr; cbn; apply evalExpr_zext_congr; reflexivity.
    Local Transparent trunc zext.
  Qed.

  (* --- The two stages --- *)

  Lemma fmaStage1_eval : forall (ia im : bool) rm a b2 c2 (ua ub uc : type UK) (np : bool) prod,
    evalLetExpr (fmaStage1 bm e f type (ia ,, (im ,, (rm ,, (a ,, (b2 ,, (c2 ,, (ua ,, (ub ,, (uc ,, (np ,, tt)))))))))) prod) =
    (ia ,, (im ,, (rm ,,
      ((if ia then evalExpr (widenPre e f type (f + 5) (evalLetExpr (addPre e f type rm a b2 ua ub)))
        else if im then evalExpr (widenPre e f type (2 * f + 2) (evalLetExpr (mulPre bm e f type rm ua ub prod)))
        else evalLetExpr (fmaPre bm e f type rm c2 ua ub uc np prod)) ,, tt)))).
  Proof. intros; timeout 30 reflexivity. Qed.

  Lemma fmaStage2_eval : forall (ia im : bool) rm (pre : type (RndPreK e f (2 * f + 6))),
    evalLetExpr (fmaStage2 bm e f type (ia ,, (im ,, (rm ,, (pre ,, tt))))) =
    if ia then evalLetExpr (postRound bm e f type (f + 5) rm (evalExpr (narrowPre e f type (f + 5) pre)))
    else if im then evalLetExpr (postRound bm e f type (2 * f + 2) rm (evalExpr (narrowPre e f type (2 * f + 2) pre)))
    else evalLetExpr (postRound bm e f type (2 * f + 6) rm pre).
  Proof. intros; timeout 30 reflexivity. Qed.

  Lemma fmaFinishCore_eval : forall (ia im : bool) rm a b2 c2 (ua ub uc : type UK) (np : bool) prod,
    evalLetExpr (fmaFinishCore bm e f type (ia ,, (im ,, (rm ,, (a ,, (b2 ,, (c2 ,, (ua ,, (ub ,, (uc ,, (np ,, tt)))))))))) prod) =
    if ia then evalLetExpr (addCore bm e f type rm a b2 ua ub)
    else if im then evalLetExpr (mulFinish bm e f type rm ua ub prod)
    else evalLetExpr (fmaFinish bm e f type rm c2 ua ub uc np prod).
  Proof. intros; timeout 30 reflexivity. Qed.

  Theorem fmaStages_eq : forall (info : type (FmaInfoK e f)) prod,
    evalLetExpr (fmaStage2 bm e f type (evalLetExpr (fmaStage1 bm e f type info prod))) =
    evalLetExpr (fmaFinishCore bm e f type info prod).
  Proof.
    intros [ia [im [rm [a [b2 [c2 [ua [ub [uc [np []]]]]]]]]]] prod.
    rewrite fmaStage1_eval, fmaStage2_eval, fmaFinishCore_eval.
    destruct ia; [rewrite narrow_widen by lia; apply addPre_post |].
    destruct im; [rewrite narrow_widen by lia; apply mulPre_post | apply fmaPre_post].
  Qed.
End FmaStages.
