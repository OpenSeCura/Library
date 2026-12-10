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
 * Lemmas about the atomic FPU spec (`SpecFpuLemmas.v`):
 * - every action of `SpecFpu.v` computes its Gallina semantics (`evalActionPropGen_fpuExec`, ...);
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics Composition Theorems HelperLemmas.
From Common Require Import Util.
From Fpu Require Import FpCore FpuArch SpecFpu FpuArchLemmas.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope guru_scope.

(* OR on bit vectors. *)
Lemma bits_or_0_l : forall n (x : bits n), Zmod.or Zmod.zero x = x.
Proof. intros n x; apply Zmod.to_Z_inj; rewrite bits.unsigned_or, Zmod.to_Z_0; apply Z.lor_0_l. Qed.

Lemma bits_or_0_r : forall n (x : bits n), Zmod.or x Zmod.zero = x.
Proof. intros n x; apply Zmod.to_Z_inj; rewrite bits.unsigned_or, Zmod.to_Z_0; apply Z.lor_0_r. Qed.

Lemma bits_or_comm : forall n (x y : bits n), Zmod.or x y = Zmod.or y x.
Proof. intros n x y; apply Zmod.to_Z_inj; rewrite !bits.unsigned_or; apply Z.lor_comm. Qed.

Lemma bits_or_assoc : forall n (x y z : bits n), Zmod.or (Zmod.or x y) z = Zmod.or x (Zmod.or y z).
Proof. intros n x y z; apply Zmod.to_Z_inj; rewrite !bits.unsigned_or; symmetry; apply Z.lor_assoc. Qed.

Lemma evalExpr_Or2 : forall w (a b : Expr type (Bit w)),
  evalExpr (Or [a; b]) = Zmod.or (evalExpr a) (evalExpr b).
Proof. intros w a b; cbn [evalExpr fold_left map]; apply (f_equal2 Zmod.or); [apply bits_or_0_l | reflexivity]. Qed.

(* One-step evaluation of action constructors (head position only). *)
Lemma evp_LetAction : forall {t} (env : Env t) s {k k'} (a : Action type t k') (cont : type k' -> Action type t k) S Q,
  evalActionPropGen env (LetAction s a cont) S Q <-> evalActionPropGen env a S (fun S' r => evalActionPropGen env (cont r) S' Q).
Proof. intros; apply iff_refl. Qed.

Lemma evp_LetExp : forall {t} (env : Env t) s {k k'} (e : Expr type k') (cont : type k' -> Action type t k) S Q,
  evalActionPropGen env (LetExp s e cont) S Q <-> evalActionPropGen env (cont (evalExpr e)) S Q.
Proof. intros; apply iff_refl. Qed.

Lemma evp_IfElse : forall {t} (env : Env t) s (p : Expr type Bool) {k k'} (tb fb : Action type t k')
  (cont : type k' -> Action type t k) S Q,
  evalActionPropGen env (IfElse s p tb fb cont) S Q <->
  (if evalExpr p then evalActionPropGen env tb S (fun S' r => evalActionPropGen env (cont r) S' Q)
   else evalActionPropGen env fb S (fun S' r => evalActionPropGen env (cont r) S' Q)).
Proof. intros; cbn [evalActionPropGen]; destruct (evalExpr p); apply iff_refl. Qed.

Lemma evp_Return : forall {t} (env : Env t) {k} (e : Expr type k) S Q,
  evalActionPropGen env (Return e) S Q <-> Q S (evalExpr e).
Proof. intros; apply iff_refl. Qed.

Lemma fold_left_orb_true : forall (l : list bool) b,
  fold_left orb l b = true -> b = true \/ Exists (fun x => x = true) l.
Proof.
  induction l as [| y l IH]; intros b H; cbn [fold_left] in H; [left; exact H |].
  destruct (IH _ H) as [Hb | Hl]; [| right; right; exact Hl].
  apply orb_true_iff in Hb; destruct Hb as [Hb | Hy]; [left; exact Hb | right; left; exact Hy].
Qed.

Lemma evalExpr_Or_true : forall (ls : list (Expr type Bool)),
  evalExpr (Or ls) = true -> Exists (fun e : Expr type Bool => evalExpr e = true) ls.
Proof.
  intros ls H; cbn [evalExpr evalOrBinary evalBinary KindCustomInd getDefault] in H.
  destruct (fold_left_orb_true _ _ H) as [Hf | Hex]; [discriminate Hf |].
  apply Exists_map in Hex; exact Hex.
Qed.

Lemma evalExpr_Not_false : forall (ex : Expr type Bool), evalExpr (Not ex) = false -> evalExpr ex = true.
Proof. intros ex H; cbn [evalExpr evalNot KindCustomInd] in H; destruct (evalExpr ex); [reflexivity | discriminate]. Qed.

(* The union tag of an operation family, by its name in `FpuOpList` (`-1` for a name that is
 * not a family, which is no family's tag). *)
Definition famTag (narrow : list FpFmt) (name : string) : Z :=
  match getFinStructOption name (FpuOpList narrow) with
  | Some i => Z.of_nat (finNum i)
  | None => -1
  end.

Section SpecLemmas.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Variable bm : bool.

  (* ---------------------------------------------------------------------------
   * 2. THE ACTIONS COMPUTE THEIR SEMANTICS
   * --------------------------------------------------------------------------- *)

  Context {env : Env (fpuArchTree flen)}.

  Lemma evalActionPropGen_fpuRead : forall (idx : Expr type (Bit FprIdxSz)) (s : ArchSt flen) P,
    evalActionPropGen env (fpuRead F type idx) s P <-> P s (archFpr flen s (evalExpr idx)).
  Proof. intros; apply evalActionPropGen_archReadFpr. Qed.

  Lemma evalActionPropGen_fpuWrite : forall (idx : Expr type (Bit FprIdxSz)) (v : Expr type (Bit flen)) (s : ArchSt flen) P,
    evalActionPropGen env (fpuWrite F type idx v) s P <->
    P (writeSem F s (evalExpr idx) (evalExpr v)) Zmod.zero.
  Proof.
    intros; unfold fpuWrite; cbn [evalActionPropGen].
    rewrite evalActionPropGen_archWriteFpr, evalActionPropGen_archWriteFs; reflexivity.
  Qed.

  Lemma evalActionPropGen_frmRead : forall (s : ArchSt flen) P,
    evalActionPropGen env (frmRead F type) s P <-> P s (archFrm flen s).
  Proof. intros; apply evalActionPropGen_archReadFrm. Qed.

  Lemma evalActionPropGen_frmWrite : forall (v : Expr type (Bit 3)) (s : ArchSt flen) P,
    evalActionPropGen env (frmWrite F type v) s P <-> P (frmWriteSem F s (evalExpr v)) Zmod.zero.
  Proof.
    intros; unfold frmWrite; cbn [evalActionPropGen].
    rewrite evalActionPropGen_archWriteFrm, evalActionPropGen_archWriteFs; reflexivity.
  Qed.

  Lemma evalActionPropGen_fflagsRead : forall (s : ArchSt flen) P,
    evalActionPropGen env (fflagsRead F type) s P <-> P s (archFflags flen s).
  Proof. intros; apply evalActionPropGen_archReadFflags. Qed.

  Lemma evalActionPropGen_fflagsWrite : forall (v : Expr type (Bit 5)) (s : ArchSt flen) P,
    evalActionPropGen env (fflagsWrite F type v) s P <-> P (fflagsWriteSem F s (evalExpr v)) Zmod.zero.
  Proof.
    intros; unfold fflagsWrite; cbn [evalActionPropGen].
    rewrite evalActionPropGen_archWriteFflags, evalActionPropGen_archWriteFs; reflexivity.
  Qed.

  Lemma evalActionPropGen_fcsrRead : forall (s : ArchSt flen) P,
    evalActionPropGen env (fcsrRead F type) s P <-> P s (fcsrOf F s).
  Proof.
    intros; unfold fcsrRead; cbn [evalActionPropGen].
    rewrite evalActionPropGen_archReadFrm, evalActionPropGen_archReadFflags; reflexivity.
  Qed.

  Lemma evalActionPropGen_fcsrWrite : forall (v : Expr type (Bit 8)) (s : ArchSt flen) P,
    evalActionPropGen env (fcsrWrite F type v) s P <-> P (fcsrWriteSem F s (evalExpr v)) Zmod.zero.
  Proof.
    intros; unfold fcsrWrite; cbn [evalActionPropGen].
    rewrite evalActionPropGen_archWriteFrm, evalActionPropGen_archWriteFflags, evalActionPropGen_archWriteFs.
    reflexivity.
  Qed.

  Lemma evalActionPropGen_fsRead : forall (s : ArchSt flen) P,
    evalActionPropGen env (fsRead F type) s P <-> P s (archFs flen s).
  Proof. intros; apply evalActionPropGen_archReadFs. Qed.

  Lemma evalActionPropGen_fsWrite : forall (v : Expr type (Bit 2)) (s : ArchSt flen) P,
    evalActionPropGen env (fsWrite F type v) s P <-> P (fsWriteSem F s (evalExpr v)) Zmod.zero.
  Proof. intros; apply evalActionPropGen_archWriteFs. Qed.

  Lemma evalActionPropGen_fpuExec : forall (pkt : type (FpuPktK narrow)) (x : bits xlen) (s : ArchSt flen) P,
    evalActionPropGen env (fpuExec bm F xlen wlen narrow type pkt x) s P <->
    P (execSem bm F xlen wlen narrow s pkt x) ((execRes bm F xlen wlen narrow s pkt x) @% "xres").
  Proof.
    (* Head-position rewrites only: `cbn` here makes the kernel re-check expensive. *)
    intros pkt x s P; unfold fpuExec.
    rewrite evp_LetAction, evalActionPropGen_archReadFpr; cbv beta.
    rewrite evp_LetAction, evalActionPropGen_archReadFpr; cbv beta.
    rewrite evp_LetAction, evalActionPropGen_archReadFpr; cbv beta.
    rewrite evp_LetAction, evalActionPropGen_archReadFrm; cbv beta.
    rewrite evp_LetExp; cbv beta.
    rewrite evp_LetAction, evalActionPropGen_toAction; cbv beta.
    unfold execSem, execRes, applyRes.
    match goal with
    | |- context [evalLetExpr (execCompute ?bmv ?fF ?xl ?wl ?fn type pkt ?rm ?a ?b ?c x)] =>
        replace (evalLetExpr (execCompute bmv fF xl wl fn type pkt rm a b c x)) with
          (execResOf bm F xlen wlen narrow pkt (rmOf pkt (archFrm flen s)) (archFpr flen s (pktRs1 pkt))
                     (archFpr flen s (pktRs2 pkt)) (archFpr flen s (pktRs3 pkt)) x)
          by (unfold execResOf; f_equal)
    end.
    set (r := execResOf bm F xlen wlen narrow pkt _ _ _ _ x).
    rewrite evp_IfElse.
    change (evalExpr (##r`"writesF")) with (r @% "writesF").
    clearbody r.
    destruct (r @% "writesF") eqn:Hw.
    - rewrite evalActionPropGen_archWriteFpr; cbv beta.
      rewrite evp_LetAction, evalActionPropGen_archReadFflags; cbv beta.
      rewrite evp_LetAction, evalActionPropGen_archWriteFflags; cbv beta.
      rewrite evp_LetAction, evalActionPropGen_archWriteFs; cbv beta.
      rewrite evp_Return, evalExpr_Or2; cbn [evalExpr]; apply iff_refl.
    - rewrite evp_Return; cbv beta.
      rewrite evp_LetAction, evalActionPropGen_archReadFflags; cbv beta.
      rewrite evp_LetAction, evalActionPropGen_archWriteFflags; cbv beta.
      rewrite evp_LetAction, evalActionPropGen_archWriteFs; cbv beta.
      rewrite evp_Return, evalExpr_Or2; cbn [evalExpr]; apply iff_refl.
  Qed.

  (* ---------------------------------------------------------------------------
   * 2b. A REGISTER WRITE COMMUTES WITH AN OPERATION THAT DOES NOT TOUCH THE REGISTER
   *
   * For a parent proof that applies a write (e.g. a load's fill) after operations that come
   * later in program order: an operation whose sources are not `r`, and which does not write
   * `r`, computes the same result and commutes with the write of `r`.
   * --------------------------------------------------------------------------- *)

  Lemma archFrm_setFpr : forall (s : ArchSt flen) r v, archFrm flen (archSetFpr flen s r v) = archFrm flen s.
  Proof. reflexivity. Qed.

  Lemma archFflags_setFpr : forall (s : ArchSt flen) r v, archFflags flen (archSetFpr flen s r v) = archFflags flen s.
  Proof. reflexivity. Qed.

  (* The result does not depend on a register that is not a source. *)
  Lemma execRes_setFpr : forall (s : ArchSt flen) pkt x r v,
    pktRs1 pkt <> r -> pktRs2 pkt <> r -> pktRs3 pkt <> r ->
    execRes bm F xlen wlen narrow (archSetFpr flen s r v) pkt x = execRes bm F xlen wlen narrow s pkt x.
  Proof.
    intros s pkt x r v H1 H2 H3; unfold execRes.
    rewrite archFrm_setFpr, !archFpr_setFpr_other by assumption; reflexivity.
  Qed.

  (* An op whose result is written to an f register is not an integer-result op.  (The converse
   * fails only for a narrow conversion whose `nidx` names no entry of `narrow`: it writes
   * nothing.) *)
  Lemma execResOf_writesF : forall pkt rm (a b c : bits flen) (x : bits xlen),
    (execResOf bm F xlen wlen narrow pkt rm a b c x) @% "writesF" = true ->
    evalExpr (opWritesXE narrow type (pkt @% "op")) = false.
  Proof.
    intros pkt rm a b c x H.
    destruct (evalExpr (isNarrowE narrow type (pkt @% "op"))) eqn:Hn.
    - (* A narrow conversion: its tag is not that of an integer-result family. *)
      revert Hn; generalize (pkt @% "op"); intros [d t] Hn.
      change (Zmod.eqb t (Zmod.of_Z _ (famTag narrow "cvtN")) = true) in Hn.
      apply Zmod.eqb_eq in Hn; subst t; reflexivity.
    - (* An ordinary op: `writesF` is the negation of the test. *)
      assert (E : (execResOf bm F xlen wlen narrow pkt rm a b c x) @% "writesF" =
                  negb (evalExpr (opWritesXE narrow type (pkt @% "op")))).
      { unfold execResOf, execCompute, mainRes; cbn [evalLetExpr]; cbn [evalExpr].
        match goal with |- context [evalExpr (isNarrowE narrow type ?o)] =>
          replace (evalExpr (isNarrowE narrow type o)) with false by (symmetry; exact Hn) end.
        reflexivity. }
      rewrite E in H; destruct (evalExpr (opWritesXE narrow type (pkt @% "op"))); [discriminate H | reflexivity].
  Qed.

  (* The destination premise is on the packet: if the op is not an integer-result op (`wfOf pkt`
   * in the impl proofs), its `rd` is not `r`. *)
  Lemma execSem_setFpr_comm : forall (s : ArchSt flen) pkt x r v,
    pktRs1 pkt <> r -> pktRs2 pkt <> r -> pktRs3 pkt <> r ->
    (evalExpr (opWritesXE narrow type (pkt @% "op")) = false -> pktRd pkt <> r) ->
    execSem bm F xlen wlen narrow (archSetFpr flen s r v) pkt x =
    archSetFpr flen (execSem bm F xlen wlen narrow s pkt x) r v.
  Proof.
    intros s pkt x r v H1 H2 H3 Hd; unfold execSem.
    assert (Hd' : (execRes bm F xlen wlen narrow s pkt x) @% "writesF" = true -> pktRd pkt <> r)
      by (intros Hw; exact (Hd (execResOf_writesF _ _ _ _ _ _ Hw))).
    clear Hd.
    rewrite (execRes_setFpr s pkt x r v H1 H2 H3).
    set (res := execRes bm F xlen wlen narrow s pkt x) in *; clearbody res.
    unfold applyRes; rewrite archFflags_setFpr.
    destruct (res @% "writesF").
    - rewrite (archSetFpr_comm flen s r (pktRd pkt) v (res @% "res"))
        by (intros E; exact (Hd' eq_refl (eq_sym E))).
      reflexivity.
    - reflexivity.
  Qed.
  (* ---------------------------------------------------------------------------
   * The sources an operation reads
   * --------------------------------------------------------------------------- *)

  Definition usesRs1 (pkt : type (FpuPktK narrow)) : bool := evalExpr (usesRs1E narrow type (Var type (FpuOpK narrow) (pkt @% "op"))).
  Definition usesRs2 (pkt : type (FpuPktK narrow)) : bool := evalExpr (usesRs2E narrow type (Var type (FpuOpK narrow) (pkt @% "op"))).
  Definition usesRs3 (pkt : type (FpuPktK narrow)) : bool := evalExpr (usesRs3E narrow type (Var type (FpuOpK narrow) (pkt @% "op"))).

  (* An operand, or zero if the operation does not read it. *)
  Definition maskV (used : bool) (v : bits flen) : bits flen := if used then v else Zmod.zero.

  Lemma tagTest_eq : forall (op : type (FpuOpK narrow)) i,
    evalExpr (ReadUnionTag (Var type (FpuOpK narrow) op) i) = true -> op.(Snd) = Zmod.of_Z _ (Z.of_nat (finNum i)).
  Proof. intros [d t] i H; apply Zmod.eqb_eq; exact H. Qed.

  (* --- Each unit core reads only its own operands --- *)

  Local Abbreviation e := (fmtE F).
  Local Abbreviation f := (fmtF F).
  Local Abbreviation ReqT := (type (FpReqK e f xlen)).

  Lemma fpuCompute_dispatch_gen : forall (req : ReqT),
    evalLetExpr (fpuCompute bm e f xlen wlen type req) =
    if req @% "op" @% "div"
    then evalExpr (fpRes e f xlen type (evalLetExpr (divSpec bm e f xlen type req)))
    else if req @% "op" @% "sqrt"
    then evalExpr (fpRes e f xlen type (evalLetExpr (sqrtSpec bm e f xlen type req)))
    else if evalExpr (isQuickF type (req @% "op"))
    then evalExpr (fpRes e f xlen type (evalLetExpr (quickFSpec bm e f xlen wlen type req)))
    else if evalExpr (isToInt type (req @% "op"))
    then evalExpr (intRes e f xlen type (evalLetExpr (toIntSpec bm e f xlen wlen type req)))
    else evalExpr (fpRes e f xlen type (evalLetExpr (fmaSpec bm e f xlen type req))).
  Proof. intros; exact eq_refl. Qed.

  Lemma fmaSpec_fin : forall (req : ReqT),
    let info := evalLetExpr (fmaInfoOf bm e f xlen type req) in
    evalLetExpr (fmaSpec bm e f xlen type req) =
    evalLetExpr (fmaFinishCore bm e f type info
                   (evalExpr (sigProduct f type (info @% "ua" @% "sig") (info @% "ub" @% "sig")))).
  Proof.
    intros req info; unfold fmaSpec; cbn [evalLetExpr].
    apply f_equal; apply (f_equal2 (fmaFinishCore bm e f type)); timeout 20 reflexivity.
  Qed.

  (* An addition or a multiplication does not read the addend. *)
  Lemma fmaFin_indep : forall (i i' : type (FmaInfoK e f)) prod,
    i @% "isAdd" = i' @% "isAdd" -> i @% "isMul" = i' @% "isMul" -> i @% "rm" = i' @% "rm" ->
    i @% "a" = i' @% "a" -> i @% "b2" = i' @% "b2" -> i @% "ua" = i' @% "ua" -> i @% "ub" = i' @% "ub" ->
    i @% "isAdd" || i @% "isMul" = true ->
    evalLetExpr (fmaFinishCore bm e f type i prod) = evalLetExpr (fmaFinishCore bm e f type i' prod).
  Proof.
    intros [ia [im [rm [a [b2 [c2 [ua [ub [uc [np []]]]]]]]]]] [ia' [im' [rm' [a' [b2' [c2' [ua' [ub' [uc' [np' []]]]]]]]]]] prod
      H1 H2 H3 H4 H5 H6 H7 H.
    change (ia = ia') in H1; change (im = im') in H2; change (rm = rm') in H3; change (a = a') in H4.
    change (b2 = b2') in H5; change (ua = ua') in H6; change (ub = ub') in H7; change (ia || im = true) in H.
    subst ia' im' rm' a' b2' ua' ub'.
    destruct ia; [timeout 20 reflexivity |].
    destruct im; [timeout 20 reflexivity | discriminate H].
  Qed.

  Lemma fmaSpec_indep : forall (r r' : ReqT),
    r @% "op" = r' @% "op" -> r @% "rm" = r' @% "rm" -> r @% "a" = r' @% "a" -> r @% "b" = r' @% "b" ->
    r @% "op" @% "add" || r @% "op" @% "mul" = true ->
    evalLetExpr (fmaSpec bm e f xlen type r) = evalLetExpr (fmaSpec bm e f xlen type r').
  Proof.
    intros [op [rm [a [b [c [x []]]]]]] [op' [rm' [a' [b' [c' [x' []]]]]]] H1 H2 H3 H4 H.
    change (op = op') in H1; change (rm = rm') in H2; change (a = a') in H3; change (b = b') in H4.
    subst op' rm' a' b'.
    rewrite !fmaSpec_fin; cbv zeta.
    set (i := evalLetExpr (fmaInfoOf bm e f xlen type (op ,, (rm ,, (a ,, (b ,, (c ,, (x ,, tt)))))))).
    set (i' := evalLetExpr (fmaInfoOf bm e f xlen type (op ,, (rm ,, (a ,, (b ,, (c' ,, (x' ,, tt)))))))).
    transitivity (evalLetExpr (fmaFinishCore bm e f type i'
                    (evalExpr (sigProduct f type (i @% "ua" @% "sig") (i @% "ub" @% "sig"))))).
    - apply fmaFin_indep; try (timeout 20 reflexivity); exact H.
    - timeout 20 reflexivity.
  Qed.

  (* A division reads `a` and `b` only. *)
  Lemma divSpec_indep : forall (r r' : ReqT),
    r @% "rm" = r' @% "rm" -> r @% "a" = r' @% "a" -> r @% "b" = r' @% "b" ->
    evalLetExpr (divSpec bm e f xlen type r) = evalLetExpr (divSpec bm e f xlen type r').
  Proof.
    intros [op [rm [a [b [c [x []]]]]]] [op' [rm' [a' [b' [c' [x' []]]]]]] H2 H3 H4.
    change (rm = rm') in H2; change (a = a') in H3; change (b = b') in H4; subst rm' a' b'.
    timeout 20 reflexivity.
  Qed.

  Local Abbreviation unp := (fun (v : bits flen) => evalLetExpr (fpUnpack bm e f type v)).

  Definition reqT (od : type FpOpDK) (rm : bits 3) (a b c : bits flen) (x : bits xlen) : ReqT :=
    (od ,, (rm ,, (a ,, (b ,, (c ,, (x ,, tt)))))).

  Lemma sqrtSpec_indep : forall od od' rm a b b' c c' x x',
    evalLetExpr (sqrtSpec bm e f xlen type (reqT od rm a b c x)) =
    evalLetExpr (sqrtSpec bm e f xlen type (reqT od' rm a b' c' x')).
  Proof. intros; exact eq_refl. Qed.

  Lemma divSpec_indep_c : forall od od' rm a b c c' x x',
    evalLetExpr (divSpec bm e f xlen type (reqT od rm a b c x)) =
    evalLetExpr (divSpec bm e f xlen type (reqT od' rm a b c' x')).
  Proof. intros; exact eq_refl. Qed.

  Lemma quickFSpec_core : forall od rm a b c x,
    evalLetExpr (quickFSpec bm e f xlen wlen type (reqT od rm a b c x)) =
    evalLetExpr (quickFCore bm e f xlen wlen type od x rm a b (unp a) (unp b)).
  Proof. intros; exact eq_refl. Qed.

  Lemma toIntSpec_core : forall od rm a b c x,
    evalLetExpr (toIntSpec bm e f xlen wlen type (reqT od rm a b c x)) =
    evalLetExpr (toIntCore bm e f xlen wlen type od rm a b (unp a) (unp b)).
  Proof. intros; exact eq_refl. Qed.

  Ltac destr_od od :=
    destruct od as [?o_add [?o_mul [?o_fma [?o_div [?o_sqrt [?o_minmax [?o_sgnj [?o_cmp [?o_fclass
                   [?o_cvtFI [?o_cvtIF [?o_round ?o_opts]]]]]]]]]]]].

  (* A conversion from an integer reads no f register. *)
  Lemma quickFCore_cvtIF : forall (od : type FpOpDK) x rm a b ua ub a' b' ua' ub',
    od @% "minmax" = false -> od @% "sgnj" = false -> od @% "cvtIF" = true ->
    evalLetExpr (quickFCore bm e f xlen wlen type od x rm a b ua ub) =
    evalLetExpr (quickFCore bm e f xlen wlen type od x rm a' b' ua' ub').
  Proof.
    intros od x rm a b ua ub a' b' ua' ub' Hm Hs Hc; destr_od od.
    change (o_minmax = false) in Hm; change (o_sgnj = false) in Hs; change (o_cvtIF = true) in Hc; subst.
    exact eq_refl.
  Qed.

  (* A rounding to an integral value reads `a` only. *)
  Lemma quickFCore_round : forall (od : type FpOpDK) x rm a b ua ub b' ub',
    od @% "minmax" = false -> od @% "sgnj" = false -> od @% "cvtIF" = false ->
    evalLetExpr (quickFCore bm e f xlen wlen type od x rm a b ua ub) =
    evalLetExpr (quickFCore bm e f xlen wlen type od x rm a b' ua ub').
  Proof.
    intros od x rm a b ua ub b' ub' Hm Hs Hc; destr_od od.
    change (o_minmax = false) in Hm; change (o_sgnj = false) in Hs; change (o_cvtIF = false) in Hc; subst.
    exact eq_refl.
  Qed.

  (* A conversion to an integer, and a classification, read `a` only. *)
  Lemma toIntCore_cvtFI : forall (od : type FpOpDK) rm a b ua ub b' ub',
    od @% "cvtFI" = true ->
    evalLetExpr (toIntCore bm e f xlen wlen type od rm a b ua ub) =
    evalLetExpr (toIntCore bm e f xlen wlen type od rm a b' ua ub').
  Proof.
    intros od rm a b ua ub b' ub' Hc; destr_od od; change (o_cvtFI = true) in Hc; subst; exact eq_refl.
  Qed.

  Lemma toIntCore_fclass : forall (od : type FpOpDK) rm a b ua ub b' ub',
    od @% "cvtFI" = false -> od @% "cmp" = false ->
    evalLetExpr (toIntCore bm e f xlen wlen type od rm a b ua ub) =
    evalLetExpr (toIntCore bm e f xlen wlen type od rm a b' ua ub').
  Proof.
    intros od rm a b ua ub b' ub' Hc Hp; destr_od od.
    change (o_cvtFI = false) in Hc; change (o_cmp = false) in Hp; subst; exact eq_refl.
  Qed.

  (* The operands the core reads, following its dispatch (for any flags, one-hot or not). *)
  Definition needA (od : type FpOpDK) : bool :=
    if od @% "div" then true else if od @% "sqrt" then true
    else if evalExpr (isQuickF type od)
         then (if od @% "minmax" then true else if od @% "sgnj" then true else negb (od @% "cvtIF"))
         else true.

  Definition needB (od : type FpOpDK) : bool :=
    if od @% "div" then true else if od @% "sqrt" then false
    else if evalExpr (isQuickF type od) then (if od @% "minmax" then true else od @% "sgnj")
    else if evalExpr (isToInt type od) then (if od @% "cvtFI" then false else od @% "cmp")
    else true.

  Definition needC (od : type FpOpDK) : bool :=
    if od @% "div" then false else if od @% "sqrt" then false
    else if evalExpr (isQuickF type od) then false
    else if evalExpr (isToInt type od) then false
    else negb (od @% "add" || od @% "mul").

  Ltac simp_if :=
    repeat match goal with
           | |- context [if ?c then ?x else ?y] =>
               let b := eval lazy in c in
               match b with
               | true => change (if c then x else y) with x
               | false => change (if c then x else y) with y
               end
           end.

  (* Use the hypotheses on the operands that are read; drop the others. *)
  Ltac use_need :=
    repeat match goal with
           | H : ?n = true -> ?u = ?w |- _ => first [specialize (H eq_refl); subst w | clear H]
           end.

  (* The decoded operation in the goal. *)
  Ltac od_of k := match goal with |- context [reqT ?o _ _ _ _ _] => k o end.
  Ltac qod_of k := match goal with |- context [quickFCore bm e f xlen wlen type ?o _ _ _ _ _ _] => k o end.
  Ltac iod_of k := match goal with |- context [toIntCore bm e f xlen wlen type ?o _ _ _ _ _] => k o end.

  (* The core's result depends only on the operands it reads. *)
  Theorem fpuCompute_indep : forall od rm a b c a' b' c' x,
    (needA od = true -> a = a') -> (needB od = true -> b = b') -> (needC od = true -> c = c') ->
    evalLetExpr (fpuCompute bm e f xlen wlen type (reqT od rm a b c x)) =
    evalLetExpr (fpuCompute bm e f xlen wlen type (reqT od rm a' b' c' x)).
  Proof.
    intros od rm a b c a' b' c' x HA HB HC.
    rewrite !fpuCompute_dispatch_gen.
    change ((reqT od rm a b c x) @% "op") with od; change ((reqT od rm a' b' c' x) @% "op") with od.
    destr_od od.
    destruct o_div.
    { use_need; simp_if; od_of ltac:(fun o => rewrite (divSpec_indep_c o o rm a b c c' x x)); reflexivity. }
    destruct o_sqrt.
    { use_need; simp_if; od_of ltac:(fun o => rewrite (sqrtSpec_indep o o rm a b b' c c' x x)); reflexivity. }
    destruct o_minmax.
    { use_need; simp_if; rewrite !quickFSpec_core; reflexivity. }
    destruct o_sgnj.
    { use_need; simp_if; rewrite !quickFSpec_core; reflexivity. }
    destruct o_cvtIF.
    { use_need; simp_if; rewrite !quickFSpec_core.
      qod_of ltac:(fun o => rewrite (quickFCore_cvtIF o x rm a b (unp a) (unp b) a' b' (unp a') (unp b')) by reflexivity); reflexivity. }
    destruct o_round.
    { use_need; simp_if; rewrite !quickFSpec_core.
      qod_of ltac:(fun o => rewrite (quickFCore_round o x rm a b (unp a) (unp b) b' (unp b')) by reflexivity); reflexivity. }
    destruct o_cvtFI.
    { use_need; simp_if; rewrite !toIntSpec_core.
      iod_of ltac:(fun o => rewrite (toIntCore_cvtFI o rm a b (unp a) (unp b) b' (unp b')) by reflexivity); reflexivity. }
    destruct o_cmp.
    { use_need; simp_if; rewrite !toIntSpec_core; reflexivity. }
    destruct o_fclass.
    { use_need; simp_if; rewrite !toIntSpec_core.
      iod_of ltac:(fun o => rewrite (toIntCore_fclass o rm a b (unp a) (unp b) b' (unp b')) by reflexivity); reflexivity. }
    destruct o_add.
    { use_need; simp_if.
      od_of ltac:(fun o => rewrite (fmaSpec_indep (reqT o rm a b c x) (reqT o rm a b c' x)) by reflexivity); reflexivity. }
    destruct o_mul.
    { use_need; simp_if.
      od_of ltac:(fun o => rewrite (fmaSpec_indep (reqT o rm a b c x) (reqT o rm a b c' x)) by reflexivity); reflexivity. }
    use_need; reflexivity.
  Qed.

  (* Only a conversion from an integer reads the integer operand. *)
  Lemma quickFCore_x : forall (od : type FpOpDK) x x' rm a b ua ub,
    od @% "cvtIF" = false ->
    evalLetExpr (quickFCore bm e f xlen wlen type od x rm a b ua ub) =
    evalLetExpr (quickFCore bm e f xlen wlen type od x' rm a b ua ub).
  Proof.
    intros od x x' rm a b ua ub Hc; unfold quickFCore; cbn [evalLetExpr].
    (* Hide the two integer conversions, so that the comparison does not look inside them. *)
    match goal with |- context [evalLetExpr (?g x)] => generalize (evalLetExpr (g x)) end.
    match goal with |- context [evalLetExpr (?g x')] => generalize (evalLetExpr (g x')) end.
    intros i2 i1; destr_od od; change (o_cvtIF = false) in Hc; subst; exact eq_refl.
  Qed.

  Lemma fmaSpec_x : forall od rm a b c x x',
    evalLetExpr (fmaSpec bm e f xlen type (reqT od rm a b c x)) =
    evalLetExpr (fmaSpec bm e f xlen type (reqT od rm a b c x')).
  Proof. intros; rewrite !fmaSpec_fin; cbv zeta; timeout 60 reflexivity. Qed.

  Theorem fpuCompute_indep_x : forall (od : type FpOpDK) rm a b c x x', od @% "cvtIF" = false ->
    evalLetExpr (fpuCompute bm e f xlen wlen type (reqT od rm a b c x)) =
    evalLetExpr (fpuCompute bm e f xlen wlen type (reqT od rm a b c x')).
  Proof.
    intros od rm a b c x x' Hc.
    rewrite !fpuCompute_dispatch_gen.
    change ((reqT od rm a b c x) @% "op") with od; change ((reqT od rm a b c x') @% "op") with od.
    destruct (od @% "div"); [rewrite (divSpec_indep_c od od rm a b c c x x'); reflexivity |].
    destruct (od @% "sqrt"); [rewrite (sqrtSpec_indep od od rm a b b c c x x'); reflexivity |].
    destruct (evalExpr (isQuickF type od)); [rewrite !quickFSpec_core, (quickFCore_x od x x' _ _ _ _ _ Hc); reflexivity |].
    destruct (evalExpr (isToInt type od)); [rewrite !toIntSpec_core; reflexivity |].
    rewrite (fmaSpec_x od rm a b c x x'); reflexivity.
  Qed.

  (* --- From the decoded flags to the packet's family --- *)

  Definition decOp (op : type (FpuOpK narrow)) : type FpOpDK := evalLetExpr (decodeOp narrow type op).

  Definition mainResV (op : type (FpuOpK narrow)) (rm : bits 3) (a b c : bits flen) (x : bits xlen) : type (FpuResK F xlen) :=
    let o := evalLetExpr (fpuCompute bm e f xlen wlen type (reqT (decOp op) rm a b c x)) in
    (o @% "res" ,, (o @% "xres" ,, (o @% "flags" ,, (negb (evalExpr (opWritesXE narrow type op)) ,, tt)))).

  Lemma execResOf_main : forall (pkt : type (FpuPktK narrow)) rm a b c x,
    evalExpr (isNarrowE narrow type (pkt @% "op")) = false ->
    execResOf bm F xlen wlen narrow pkt rm a b c x = mainResV (pkt @% "op") rm a b c x.
  Proof.
    intros pkt rm a b c x Hn.
    unfold execResOf, execCompute, mainRes; cbn [evalLetExpr].
    cbn [evalExpr].
    match goal with |- context [evalExpr (isNarrowE narrow type ?o)] =>
      replace (evalExpr (isNarrowE narrow type o)) with false by (symmetry; exact Hn) end.
    reflexivity.
  Qed.

  (* A narrow conversion reads `rs1` only. *)
  Lemma execResOf_narrow : forall (pkt : type (FpuPktK narrow)) rm a b c b' c' x,
    evalExpr (isNarrowE narrow type (pkt @% "op")) = true ->
    execResOf bm F xlen wlen narrow pkt rm a b c x = execResOf bm F xlen wlen narrow pkt rm a b' c' x.
  Proof.
    intros pkt rm a b c b' c' x Hn.
    unfold execResOf, execCompute, mainRes; cbn [evalLetExpr].
    cbn [evalExpr].
    repeat match goal with |- context [evalExpr (isNarrowE narrow type ?o)] =>
      replace (evalExpr (isNarrowE narrow type o)) with true by (symmetry; exact Hn) end.
    reflexivity.
  Qed.

  (* For one family, a fact about the flags computes. *)
  Ltac fam_flag :=
    match goal with Ht : evalExpr _ = true |- _ =>
      apply tagTest_eq in Ht;
      match goal with p : type (FpuPktK _) |- _ => destruct p as [[?d ?t] ?pk] end;
      cbn in Ht; subst;
      first [ reflexivity
            | match goal with H : _ = false |- _ => lazy in H; discriminate H end
            | match goal with H : _ = true |- _ => lazy in H; discriminate H end ]
    end.

  Ltac fam_flags H :=
    repeat (apply Exists_cons in H; destruct H as [?Ht | H]; [fam_flag |]); apply Exists_nil in H; destruct H.

  (* A family that does not read a source: the core does not read that operand either. *)
  Lemma need_uses1 : forall (pkt : type (FpuPktK narrow)),
    usesRs1 pkt = false -> needA (decOp (pkt @% "op")) = false.
  Proof.
    intros pkt U; unfold usesRs1, usesRs1E in U; apply evalExpr_Not_false in U.
    rename U into Ht; fam_flag.
  Qed.

  Lemma need_uses2 : forall (pkt : type (FpuPktK narrow)),
    evalExpr (isNarrowE narrow type (pkt @% "op")) = false ->
    usesRs2 pkt = false -> needB (decOp (pkt @% "op")) = false.
  Proof.
    intros pkt Hn U; unfold usesRs2, usesRs2E in U; apply evalExpr_Not_false, evalExpr_Or_true in U.
    fam_flags U.
  Qed.

  Lemma need_uses3 : forall (pkt : type (FpuPktK narrow)),
    evalExpr (isNarrowE narrow type (pkt @% "op")) = false ->
    usesRs3 pkt = false -> needC (decOp (pkt @% "op")) = false.
  Proof.
    intros pkt Hn U; unfold usesRs3, usesRs3E in U; apply evalExpr_Not_false, evalExpr_Or_true in U.
    fam_flags U.
  Qed.

  Lemma narrow_uses1 : forall (pkt : type (FpuPktK narrow)),
    evalExpr (isNarrowE narrow type (pkt @% "op")) = true -> usesRs1 pkt = true.
  Proof. intros pkt Ht; unfold isNarrowE in Ht; fam_flag. Qed.

  (* A result does not depend on a source the operation does not read. *)
  Theorem execResOf_mask : forall (pkt : type (FpuPktK narrow)) rm a b c x,
    execResOf bm F xlen wlen narrow pkt rm a b c x =
    execResOf bm F xlen wlen narrow pkt rm (maskV (usesRs1 pkt) a) (maskV (usesRs2 pkt) b) (maskV (usesRs3 pkt) c) x.
  Proof.
    intros pkt rm a b c x.
    destruct (evalExpr (isNarrowE narrow type (pkt @% "op"))) eqn:Hn.
    - rewrite (narrow_uses1 pkt Hn); cbn [maskV]; apply execResOf_narrow; exact Hn.
    - rewrite !(execResOf_main pkt _ _ _ _ _ Hn); unfold mainResV; cbv zeta.
      rewrite (fpuCompute_indep (decOp (pkt @% "op")) rm a b c
                 (maskV (usesRs1 pkt) a) (maskV (usesRs2 pkt) b) (maskV (usesRs3 pkt) c) x); [reflexivity | | |].
      + intros Hd; destruct (usesRs1 pkt) eqn:U; [reflexivity | rewrite (need_uses1 pkt U) in Hd; discriminate Hd].
      + intros Hd; destruct (usesRs2 pkt) eqn:U; [reflexivity | rewrite (need_uses2 pkt Hn U) in Hd; discriminate Hd].
      + intros Hd; destruct (usesRs3 pkt) eqn:U; [reflexivity | rewrite (need_uses3 pkt Hn U) in Hd; discriminate Hd].
  Qed.

  (* The result does not depend on a register that is not a source the operation reads. *)
  Lemma execRes_setFpr_used : forall (s : ArchSt flen) pkt x r v,
    (usesRs1 pkt = true -> pktRs1 pkt <> r) -> (usesRs2 pkt = true -> pktRs2 pkt <> r) ->
    (usesRs3 pkt = true -> pktRs3 pkt <> r) ->
    execRes bm F xlen wlen narrow (archSetFpr flen s r v) pkt x = execRes bm F xlen wlen narrow s pkt x.
  Proof.
    intros s pkt x r v H1 H2 H3; unfold execRes; rewrite archFrm_setFpr.
    rewrite (execResOf_mask pkt _ (archFpr flen (archSetFpr flen s r v) (pktRs1 pkt)) _ _ x).
    symmetry.
    rewrite (execResOf_mask pkt _ (archFpr flen s (pktRs1 pkt)) _ _ x).
    destruct (usesRs1 pkt); [rewrite (archFpr_setFpr_other flen s r (pktRs1 pkt) v (H1 eq_refl)) |];
      (destruct (usesRs2 pkt); [rewrite (archFpr_setFpr_other flen s r (pktRs2 pkt) v (H2 eq_refl)) |]);
      (destruct (usesRs3 pkt); [rewrite (archFpr_setFpr_other flen s r (pktRs3 pkt) v (H3 eq_refl)) |]); reflexivity.
  Qed.

  (* An operation commutes with a write to a register it neither reads nor writes. *)
  Lemma execSem_setFpr_comm_used : forall (s : ArchSt flen) pkt x r v,
    (usesRs1 pkt = true -> pktRs1 pkt <> r) -> (usesRs2 pkt = true -> pktRs2 pkt <> r) ->
    (usesRs3 pkt = true -> pktRs3 pkt <> r) ->
    (evalExpr (opWritesXE narrow type (pkt @% "op")) = false -> pktRd pkt <> r) ->
    execSem bm F xlen wlen narrow (archSetFpr flen s r v) pkt x =
    archSetFpr flen (execSem bm F xlen wlen narrow s pkt x) r v.
  Proof.
    intros s pkt x r v H1 H2 H3 Hd; unfold execSem.
    assert (Hd' : (execRes bm F xlen wlen narrow s pkt x) @% "writesF" = true -> pktRd pkt <> r)
      by (intros Hw; exact (Hd (execResOf_writesF _ _ _ _ _ _ Hw))).
    clear Hd.
    rewrite (execRes_setFpr_used s pkt x r v H1 H2 H3).
    set (res := execRes bm F xlen wlen narrow s pkt x) in *; clearbody res.
    unfold applyRes; rewrite archFflags_setFpr.
    destruct (res @% "writesF").
    - rewrite (archSetFpr_comm flen s r (pktRd pkt) v (res @% "res"))
        by (intros E; exact (Hd' eq_refl (eq_sym E))).
      reflexivity.
    - reflexivity.
  Qed.

End SpecLemmas.

(* ---------------------------------------------------------------------------
 * 3. THE OPERATION UNION: DECODING A BUILT OPERATION
 *
 * For a parent's decoder: decoding the union built for a family gives that family's flag and
 * options (all other flags false, other options cleared).
 * --------------------------------------------------------------------------- *)

Section OpUnion.
  Variable narrow : list FpFmt.

  Local Abbreviation OpL := (FpuOpList narrow).
  Local Abbreviation OpK := (FpuOpK narrow).

  Lemma kindWf_CvtNOptK : kindWf (CvtNOptK narrow) = true.
  Proof.
    unfold CvtNOptK, NIdxSz; cbn [kindWf snd andb].
    rewrite (proj2 (Z.leb_le _ _) (Z.log2_up_nonneg _)); reflexivity.
  Qed.

  Definition decOf (op : type OpK) : type FpOpDK := evalLetExpr (decodeOp narrow type op).

  (* Field projections of the decoded record (stated once; cheap lemma statements). *)
  Definition d_add (d : type FpOpDK) : bool := d @% "add".
  Definition d_mul (d : type FpOpDK) : bool := d @% "mul".
  Definition d_fma (d : type FpOpDK) : bool := d @% "fma".
  Definition d_div (d : type FpOpDK) : bool := d @% "div".
  Definition d_sqrt (d : type FpOpDK) : bool := d @% "sqrt".
  Definition d_minmax (d : type FpOpDK) : bool := d @% "minmax".
  Definition d_sgnj (d : type FpOpDK) : bool := d @% "sgnj".
  Definition d_cmp (d : type FpOpDK) : bool := d @% "cmp".
  Definition d_fclass (d : type FpOpDK) : bool := d @% "fclass".
  Definition d_cvtFI (d : type FpOpDK) : bool := d @% "cvtFI".
  Definition d_cvtIF (d : type FpOpDK) : bool := d @% "cvtIF".
  Definition d_round (d : type FpOpDK) : bool := d @% "round".
  Definition d_negB (d : type FpOpDK) : bool := d @% "negB".
  Definition d_negProd (d : type FpOpDK) : bool := d @% "negProd".
  Definition d_negAdd (d : type FpOpDK) : bool := d @% "negAdd".
  Definition d_isMax (d : type FpOpDK) : bool := d @% "isMax".
  Definition d_nanProp (d : type FpOpDK) : bool := d @% "nanProp".
  Definition d_mode (d : type FpOpDK) : bits 2 := d @% "mode".
  Definition d_quiet (d : type FpOpDK) : bool := d @% "quiet".
  Definition d_unsigned (d : type FpOpDK) : bool := d @% "unsigned".
  Definition d_wide (d : type FpOpDK) : bool := d @% "wide".
  Definition d_nx (d : type FpOpDK) : bool := d @% "nx".


  (* An option of the built family reads back with Guru's round-trip lemma, applied to the read
   * term taken from the goal (`constr_eq`: the built family's own read). *)
  Ltac opt_tac :=
    intros; unfold d_add, d_mul, d_fma, d_div, d_sqrt, d_minmax, d_sgnj, d_cmp, d_fclass, d_cvtFI,
      d_cvtIF, d_round, d_negB, d_negProd, d_negAdd, d_isMax, d_nanProp, d_mode, d_quiet, d_unsigned,
      d_wide, d_nx, decOf, decodeOp; cbn [evalLetExpr];
    match goal with |- context [?x] =>
      match x with evalExpr (ReadUnionData (Var _ _ (evalExpr (BuildUnion ?i ?e))) ?j) =>
        let a := eval cbv in (finNum i) in let b := eval cbv in (finNum j) in constr_eq a b;
        let Hr := fresh in
        assert (Hr : x = evalExpr e) by exact (evalExpr_ReadUnionData_BuildUnion OpL i e eq_refl);
        rewrite Hr; clear Hr
      end
    end;
    exact eq_refl.

  Lemma decode_add : forall p : Expr type AddOptK, d_add (decOf (evalExpr (UNION (OpL, "add" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_add_negB : forall p : Expr type AddOptK,
    d_negB (decOf (evalExpr (UNION (OpL, "add" ::= p)))) = (evalExpr p) @% "negB".
  Proof. opt_tac. Qed.

  Lemma decode_mul : d_mul (decOf (evalExpr (UNION (OpL, "mul" ::= (Const type (Bit 0) Zmod.zero))))) = true.
  Proof. exact eq_refl. Qed.

  Lemma decode_fma : forall p : Expr type FmaOptK, d_fma (decOf (evalExpr (UNION (OpL, "fma" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_fma_negProd : forall p : Expr type FmaOptK,
    d_negProd (decOf (evalExpr (UNION (OpL, "fma" ::= p)))) = (evalExpr p) @% "negProd".
  Proof. opt_tac. Qed.

  Lemma decode_fma_negAdd : forall p : Expr type FmaOptK,
    d_negAdd (decOf (evalExpr (UNION (OpL, "fma" ::= p)))) = (evalExpr p) @% "negAdd".
  Proof. opt_tac. Qed.

  Lemma decode_div : d_div (decOf (evalExpr (UNION (OpL, "div" ::= (Const type (Bit 0) Zmod.zero))))) = true.
  Proof. exact eq_refl. Qed.

  Lemma decode_sqrt : d_sqrt (decOf (evalExpr (UNION (OpL, "sqrt" ::= (Const type (Bit 0) Zmod.zero))))) = true.
  Proof. exact eq_refl. Qed.

  Lemma decode_minmax : forall p : Expr type MinMaxOptK, d_minmax (decOf (evalExpr (UNION (OpL, "minmax" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_minmax_isMax : forall p : Expr type MinMaxOptK,
    d_isMax (decOf (evalExpr (UNION (OpL, "minmax" ::= p)))) = (evalExpr p) @% "isMax".
  Proof. opt_tac. Qed.

  Lemma decode_minmax_nanProp : forall p : Expr type MinMaxOptK,
    d_nanProp (decOf (evalExpr (UNION (OpL, "minmax" ::= p)))) = (evalExpr p) @% "nanProp".
  Proof. opt_tac. Qed.

  Lemma decode_sgnj : forall p : Expr type SgnjOptK, d_sgnj (decOf (evalExpr (UNION (OpL, "sgnj" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_sgnj_mode : forall p : Expr type SgnjOptK,
    d_mode (decOf (evalExpr (UNION (OpL, "sgnj" ::= p)))) = (evalExpr p) @% "mode".
  Proof. opt_tac. Qed.

  Lemma decode_cmp : forall p : Expr type CmpOptK, d_cmp (decOf (evalExpr (UNION (OpL, "cmp" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_cmp_mode : forall p : Expr type CmpOptK,
    d_mode (decOf (evalExpr (UNION (OpL, "cmp" ::= p)))) = (evalExpr p) @% "mode".
  Proof. opt_tac. Qed.

  Lemma decode_cmp_quiet : forall p : Expr type CmpOptK,
    d_quiet (decOf (evalExpr (UNION (OpL, "cmp" ::= p)))) = (evalExpr p) @% "quiet".
  Proof. opt_tac. Qed.

  Lemma decode_fclass : d_fclass (decOf (evalExpr (UNION (OpL, "fclass" ::= (Const type (Bit 0) Zmod.zero))))) = true.
  Proof. exact eq_refl. Qed.

  Lemma decode_cvtFI : forall p : Expr type CvtOptK, d_cvtFI (decOf (evalExpr (UNION (OpL, "cvtFI" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_cvtFI_unsigned : forall p : Expr type CvtOptK,
    d_unsigned (decOf (evalExpr (UNION (OpL, "cvtFI" ::= p)))) = (evalExpr p) @% "unsigned".
  Proof. opt_tac. Qed.

  Lemma decode_cvtFI_wide : forall p : Expr type CvtOptK,
    d_wide (decOf (evalExpr (UNION (OpL, "cvtFI" ::= p)))) = (evalExpr p) @% "wide".
  Proof. opt_tac. Qed.

  Lemma decode_cvtIF : forall p : Expr type CvtOptK, d_cvtIF (decOf (evalExpr (UNION (OpL, "cvtIF" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_cvtIF_unsigned : forall p : Expr type CvtOptK,
    d_unsigned (decOf (evalExpr (UNION (OpL, "cvtIF" ::= p)))) = (evalExpr p) @% "unsigned".
  Proof. opt_tac. Qed.

  Lemma decode_cvtIF_wide : forall p : Expr type CvtOptK,
    d_wide (decOf (evalExpr (UNION (OpL, "cvtIF" ::= p)))) = (evalExpr p) @% "wide".
  Proof. opt_tac. Qed.

  Lemma decode_round : forall p : Expr type RoundOptK, d_round (decOf (evalExpr (UNION (OpL, "round" ::= p)))) = true.
  Proof. intros; exact eq_refl. Qed.

  Lemma decode_round_nx : forall p : Expr type RoundOptK,
    d_nx (decOf (evalExpr (UNION (OpL, "round" ::= p)))) = (evalExpr p) @% "nx".
  Proof. opt_tac. Qed.

  (* A narrow conversion is no core family; its options read back from the union. *)
  Lemma decode_cvtN_add : forall p : Expr type (CvtNOptK narrow),
    d_add (decOf (evalExpr (UNION (OpL, "cvtN" ::= p)))) = false.
  Proof. intros; exact eq_refl. Qed.

  Lemma cvtN_payload : forall p : Expr type (CvtNOptK narrow),
    evalExpr ((Var type OpK (evalExpr (UNION (OpL, "cvtN" ::= p)))) `! "cvtN") = evalExpr p.
  Proof.
    intros p; match goal with |- evalExpr (ReadUnionData (Var _ _ (evalExpr (BuildUnion ?i ?e))) _) = _ =>
      exact (evalExpr_ReadUnionData_BuildUnion OpL i e kindWf_CvtNOptK) end.
  Qed.

  Lemma isNarrow_cvtN : forall p : Expr type (CvtNOptK narrow),
    evalExpr (isNarrowE narrow type (evalExpr (UNION (OpL, "cvtN" ::= p)))) = true.
  Proof. intros; reflexivity. Qed.
End OpUnion.
