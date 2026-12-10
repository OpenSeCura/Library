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
 * FU correctness (`FpuFUProof.v`).
 *
 * `FUOk L V`: fu `L`, viewed through `V` (`lvHolds s xs`: state `s` holds the inputs `xs`,
 * oldest first), is a FIFO whose head, when `fuFirst` says valid, is `fuSpec x` -- the
 * destination and the spec result `SpecFpu.execResOf` of the input.  All obligations are forward
 * lemmas over `evalActionPropGen`, for every environment.
 *
 * Instances: `pipeFU_ok`, `quickFU_ok`, `dsFU_ok`, and `fpuFUs_ok` for the
 * standard fu list.  Every fu's result goes to an f register (`*_wf`).
 *
 * `intOut_spec`: the integer-result function `intOutOf` computes the spec's integer result and
 * flags of an operation whose result goes to an integer register.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics Composition Theorems HelperLemmas.
From Common Require Import IntMul ImplStaged.
From Common Require Import Util.
From Fpu Require Import FpCore ImplFpuUnits FpuArch SpecFpu FpuFU.
From Common Require Import StagedQueue.
From Common Require Import UtilLemmas.
From Fpu Require Import FpuUnitsProof CvtSplitProof CvtWidenProof SpecFpuLemmas.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope guru_scope.
Local Open Scope list_scope.

Lemma fold_left_andb_true : forall (l : list bool) b,
  fold_left andb l b = true -> b = true /\ Forall (fun x => x = true) l.
Proof.
  induction l as [| y l IH]; intros b H; cbn [fold_left] in H.
  - split; [exact H | constructor].
  - destruct (IH _ H) as [Hb Hl]; apply andb_true_iff in Hb; destruct Hb as [Hb Hy].
    split; [exact Hb | constructor; assumption].
Qed.

Lemma evalExpr_And_true : forall (ls : list (Expr type Bool)),
  evalExpr (And ls) = true -> Forall (fun e : Expr type Bool => evalExpr e = true) ls.
Proof.
  intros ls H; cbn [evalExpr] in H.
  destruct (fold_left_andb_true _ _ H) as [_ Hl].
  apply Forall_map in Hl; exact Hl.
Qed.


(* The optional tail of the standard fu list. *)
Lemma Forall_optTail : forall A (P : A -> Prop) B (l : list B) (xs : list A),
  Forall P xs -> Forall P (match l with nil => [] | _ :: _ => xs end).
Proof. intros A P B l xs H; destruct l; [constructor | exact H]. Qed.

Lemma map_optTail : forall A A' B (f : A -> A') (l : list B) (xs : list A),
  map f (match l with nil => [] | _ :: _ => xs end) = match l with nil => [] | _ :: _ => map f xs end.
Proof. intros A A' B f l xs; destruct l; reflexivity. Qed.

Lemma In_optTail : forall A B (l : list B) (xs : list A) q,
  In q (match l with nil => [] | _ :: _ => xs end) -> In q xs.
Proof. intros A B l xs q H; destruct l; [destruct H | exact H]. Qed.

(* An action of kind `Bit 0` returns the only value of that kind. *)
Lemma Q_zero : forall (T : Type) (Q : T -> type (Bit 0) -> Prop) S (z : type (Bit 0)), Q S z -> Q S Zmod.zero.
Proof. intros T Q S z H; rewrite (bits0_eq Zmod.zero z); exact H. Qed.

Section FUProof.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.

  Local Abbreviation PktK := (FpuPktK narrow).
  Local Abbreviation FU := (FU F xlen narrow).
  Local Abbreviation InK := (FUInK F xlen narrow).
  Local Abbreviation OutK := (FUOutK F xlen).

  (* The spec output for an input: destination and result. *)
  Definition fuSpec (x : type InK) : type OutK :=
    (x @% "pkt" @% "rd" ,,
     (execResOf true F xlen wlen narrow (x @% "pkt") (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x") ,, tt)).

  Definition acceptsF (L : FU) (pkt : type PktK) : bool := evalExpr (fuAccepts _ _ _ L type pkt).

  Record FUView (L : FU) := mkFUView {
    lvHolds  : TreeState ElemState (fuTree _ _ _ L) -> list (type InK) -> Prop ;
    lvReady  : TreeState ElemState (fuTree _ _ _ L) -> Prop ;
    lvCanEnq : TreeState ElemState (fuTree _ _ _ L) -> Prop
  }.

  Record FUOk (L : FU) (V : FUView L) : Prop := {
    lo_init : forall s, InitStateConsistent (fuTree _ _ _ L) s -> lvHolds L V s [] ;
    lo_canEnq : forall env s Q,
      evalActionPropGen env (fuCanEnq _ _ _ L type) s Q ->
      exists b, Q s b /\ (b = true -> lvCanEnq L V s) ;
    lo_enq : forall env s xs (x : type InK) Q,
      lvHolds L V s xs -> lvCanEnq L V s -> acceptsF L (x @% "pkt") = true ->
      evalActionPropGen env (fuEnq _ _ _ L type x) s Q ->
      exists s', Q s' Zmod.zero /\ lvHolds L V s' (xs ++ [x]) ;
    lo_first : forall env s xs Q,
      lvHolds L V s xs ->
      evalActionPropGen env (fuFirst _ _ _ L type) s Q ->
      exists o, Q s o /\
        (o @% "valid" = true -> exists x rest, xs = x :: rest /\ o @% "data" = fuSpec x /\ lvReady L V s) ;
    lo_deq : forall env s (x : type InK) xs Q,
      lvHolds L V s (x :: xs) -> lvReady L V s ->
      evalActionPropGen env (fuDeq _ _ _ L type) s Q ->
      exists s', Q s' Zmod.zero /\ lvHolds L V s' xs ;
    lo_rules : forall env r s xs Q,
      In r (fuRules _ _ _ L type) -> lvHolds L V s xs ->
      evalActionPropGen env r s Q ->
      exists s', Q s' Zmod.zero /\ lvHolds L V s' xs
  }.

  (* ---------------------------------------------------------------------------
   * 1. THE SPEC RESULT: MAIN OPS AND NARROW CONVERSIONS
   * --------------------------------------------------------------------------- *)

  Definition unboxV (G : FpFmt) (a : bits flen) : bits (fmtW G) :=
    evalExpr (fpUnbox F type G a).

  Definition reqV (op : type FpOpDK) (rm : bits 3) (a b c : bits flen) (x : bits xlen)
    : type (FpReqK (fmtE F) (fmtF F) xlen) :=
    (op ,, (rm ,, (a ,, (b ,, (c ,, (x ,, tt)))))).

  Definition boxV (G : FpFmt) (v : bits (fmtW G)) : bits flen :=
    evalExpr (fpBox F type G (Var type (Bit (fmtW G)) v)).

  Lemma evalExpr_fpBox : forall G (ex : Expr type (Bit (fmtW G))),
    evalExpr (fpBox F type G ex) = boxV G (evalExpr ex).
  Proof.
    intros G ex; unfold boxV, fpBox; cbn [evalExpr fold_left map].
    rewrite (evalExpr_zext_congr _ _ ex (Var type _ (evalExpr ex)) eq_refl); reflexivity.
  Qed.

  Definition opWritesXV (op : type (FpuOpK narrow)) : bool := evalExpr (opWritesXE narrow type op).

  Definition isNarrowV (op : type (FpuOpK narrow)) : bool := evalExpr (isNarrowE narrow type op).

  (* The decoded operation. *)
  Definition decV (op : type (FpuOpK narrow)) : type FpOpDK := evalLetExpr (decodeOp narrow type op).

  (* The result of an ordinary (non-narrow) op. *)
  Definition mainV (op : type (FpuOpK narrow)) (rm : bits 3) (a b c : bits flen) (x : bits xlen) : type (FpuResK F xlen) :=
    let o := evalLetExpr (fpuCompute true (fmtE F) (fmtF F) xlen wlen type (reqV (decV op) rm a b c x)) in
    (o @% "res" ,, (o @% "xres" ,, (o @% "flags" ,, (negb (opWritesXV op) ,, tt)))).

  Lemma fuSpec_main : forall (x : type InK),
    isNarrowV (x @% "pkt" @% "op") = false ->
    fuSpec x = (x @% "pkt" @% "rd" ,,
                (mainV (x @% "pkt" @% "op") (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x") ,, tt)).
  Proof.
    intros x Hn.
    unfold fuSpec, execResOf, execCompute, mainRes; cbn [evalLetExpr].
    cbn [evalExpr].
    match goal with |- context [evalExpr (isNarrowE narrow type ?o)] =>
      replace (evalExpr (isNarrowE narrow type o)) with false by (symmetry; exact Hn) end.
    reflexivity.
  Qed.

  (* The spec's narrow conversion of an input: one converter pair per narrow format, then the
   * selection (`narrowSel`). *)
  Definition cvtOutS (inp : type InK) : LetExpr type OutK :=
    LetE pkt  : FpuPktK narrow      <- ##inp`"pkt" ;
    LetE op   : FpuOpK narrow       <- ##pkt`"op" ;
    LetE pN   : CvtNOptK narrow     <- #op `! "cvtN" ;
    LetE toN  : Bool                <- ##pN`"toNarrow" ;
    LetE nidx : Bit (NIdxSz narrow) <- ##pN`"nidx" ;
    LetE rm   : Bit 3               <- ##inp`"rm" ;
    LetE a    : Bit (fmtW F)        <- ##inp`"a" ;
    LetE r0   : FpuResK F xlen      <- FpuRes0 F xlen type ;
    LETE r    : FpuResK F xlen      <- narrowSel true F xlen narrow type toN rm a nidx narrow 0 r0 ;
    RetE (STRUCT { "rd" ::= ##pkt`"rd" ; "res" ::= #r } : Expr type OutK).

  (* A narrow conversion: the result is what `cvtOutS` computes. *)
  Lemma fuSpec_narrow : forall (x : type InK),
    isNarrowV (x @% "pkt" @% "op") = true ->
    fuSpec x = evalLetExpr (cvtOutS x).
  Proof.
    intros x Hn.
    unfold fuSpec, execResOf, execCompute, cvtOutS; cbn [evalLetExpr].
    cbn [evalExpr].
    match goal with |- context [evalExpr (isNarrowE narrow type ?o)] =>
      replace (evalExpr (isNarrowE narrow type o)) with true by (symmetry; exact Hn) end.
    reflexivity.
  Qed.

  (* Family tests are comparisons of the union's tag (positions in `FpuOpList`). *)
  Lemma isNarrow_tag : forall (op : type (FpuOpK narrow)),
    isNarrowV op = Zmod.eqb op.(Snd) (Zmod.of_Z _ (famTag narrow "cvtN")).
  Proof. intros; reflexivity. Qed.

  Lemma isDiv_tag : forall (pkt : type PktK),
    evalExpr (isDivP narrow type pkt) = Zmod.eqb (pkt @% "op").(Snd) (Zmod.of_Z _ (famTag narrow "div")).
  Proof. intros; reflexivity. Qed.

  Lemma isSqrt_tag : forall (pkt : type PktK),
    evalExpr (isSqrtP narrow type pkt) = Zmod.eqb (pkt @% "op").(Snd) (Zmod.of_Z _ (famTag narrow "sqrt")).
  Proof. intros; reflexivity. Qed.

  Lemma decDiv_tag : forall (op : type (FpuOpK narrow)), (decV op) @% "div" = Zmod.eqb op.(Snd) (Zmod.of_Z _ (famTag narrow "div")).
  Proof. intros; reflexivity. Qed.

  Lemma decSqrt_tag : forall (op : type (FpuOpK narrow)), (decV op) @% "sqrt" = Zmod.eqb op.(Snd) (Zmod.of_Z _ (famTag narrow "sqrt")).
  Proof. intros; reflexivity. Qed.

  Lemma isNarrow_pkt : forall (pkt : type PktK), isNarrowV (pkt @% "op") = evalExpr (isCvtNP narrow type pkt).
  Proof. intros; reflexivity. Qed.

  (* A family test is a comparison of the union's tag: expose the tag of an input and replace
   * it by its value, so that every flag of the decoded operation computes. *)
  Ltac tag_of x Ht k :=
    destruct x as [[[?d ?t] ?pk] ?xr];
    change (Zmod.eqb t (Zmod.of_Z _ (famTag narrow k)) = true) in Ht; apply Zmod.eqb_eq in Ht; subst t.

  Lemma div_not_narrow : forall (pkt : type PktK),
    evalExpr (isDivP narrow type pkt) = true -> isNarrowV (pkt @% "op") = false.
  Proof. intros pkt H; rewrite isDiv_tag in H; apply Zmod.eqb_eq in H; rewrite isNarrow_tag, H; reflexivity. Qed.

  Lemma sqrt_not_narrow : forall (pkt : type PktK),
    evalExpr (isSqrtP narrow type pkt) = true -> isNarrowV (pkt @% "op") = false.
  Proof. intros pkt H; rewrite isSqrt_tag in H; apply Zmod.eqb_eq in H; rewrite isNarrow_tag, H; reflexivity. Qed.

  (* A narrow conversion's result goes to an f register. *)
  Lemma narrow_not_writesX : forall (op : type (FpuOpK narrow)), isNarrowV op = true -> opWritesXV op = false.
  Proof. intros [d t] H; rewrite isNarrow_tag in H; apply Zmod.eqb_eq in H; cbn [Snd] in H; subst t; reflexivity. Qed.

  (* `narrowSel` writes an f register if the index names an entry (or the default does). *)
  Lemma narrowSel_wf : forall (toN : bool) (rm : bits 3) (a : bits flen) (nidx : bits (NIdxSz narrow))
    (gs : list FpFmt) (k : nat) (acc : type (FpuResK F xlen)),
    (acc @% "writesF" = true \/
     Exists (fun j : nat => evalExpr (Eq (Var type (Bit (NIdxSz narrow)) nidx) (cst (NIdxSz narrow) (Z.of_nat j))) = true)
            (seq k (length gs))) ->
    (evalLetExpr (narrowSel true F xlen narrow type toN rm a nidx gs k acc)) @% "writesF" = true.
  Proof.
    intros toN rm a nidx gs; induction gs as [| G rest IH]; intros k acc H.
    - destruct H as [H | H]; [exact H | inversion H].
    - cbn [narrowSel evalLetExpr]; apply IH.
      cbn [length seq] in H.
      match goal with |- context [evalExpr (ITE ?c (Var _ _ ?blk) (Var _ _ ?acc0))] =>
        change (evalExpr (ITE c (Var type _ blk) (Var type _ acc0))) with (if evalExpr c then blk else acc0) end.
      destruct (evalExpr (Eq (Var type (Bit (NIdxSz narrow)) nidx) (cst (NIdxSz narrow) (Z.of_nat k)))) eqn:E.
      + left; unfold narrowBlock; cbn [evalLetExpr]; reflexivity.
      + destruct H as [H | H]; [left; exact H |].
        apply Exists_cons in H; destruct H as [H | H]; [rewrite H in E; discriminate E | right; exact H].
  Qed.

  (* ---------------------------------------------------------------------------
   * 2. METADATA WRAPPER
   * --------------------------------------------------------------------------- *)

  Definition metaV (x : type InK) : type FUMetaK := evalLetExpr (fuMetaOf F xlen narrow type x).

  Section WithMetaLemmas.
    Variable SK OK : Kind.
    Variable initU   : forall ty, ty (FpReqK (fmtE F) (fmtF F) xlen) -> LetExpr ty SK.
    Variable stepU   : forall ty, ty SK -> LetExpr ty SK.
    Variable finishU : forall ty, ty SK -> LetExpr ty OK.
    Variable resU    : forall ty, ty OK -> Expr ty (FpResK (fmtE F) (fmtF F) xlen).

    Definition reqOfV (x : type InK) : type (FpReqK (fmtE F) (fmtF F) xlen) :=
      reqV (decV (x @% "pkt" @% "op")) (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x").

    Lemma SV_withMeta : forall k (x : type InK),
      StageValAt (withMetaInit F xlen narrow SK initU) (withMetaStep SK stepU) k x =
      (metaV x ,, (StageValAt initU stepU k (reqOfV x) ,, tt)).
    Proof.
      induction k as [| k IH]; intros x; cbn [StageValAt]; [reflexivity |].
      rewrite IH; reflexivity.
    Qed.

    Lemma withMetaFinish_eval : forall (m : type FUMetaK) (sv : type SK),
      evalLetExpr (withMetaFinish F xlen SK OK finishU resU type (m ,, (sv ,, tt))) =
      (let r := evalExpr (resU type (evalLetExpr (finishU type sv))) in
       (m @% "rd" ,, ((r @% "res" ,,
                       (r @% "xres" ,, (r @% "flags" ,, (m @% "wf" ,, tt)))) ,, tt))).
    Proof. intros; reflexivity. Qed.
  End WithMetaLemmas.

  (* Facts from acceptance. *)
  Lemma evalExpr_Not_true : forall (ex : Expr type Bool), evalExpr (Not ex) = true -> evalExpr ex = false.
  Proof. intros ex H; cbn [evalExpr evalNot KindCustomInd] in H; destruct (evalExpr ex); [discriminate | reflexivity]. Qed.


  (* ---------------------------------------------------------------------------
   * 3. EACH FU COMPUTES THE SPEC
   * --------------------------------------------------------------------------- *)

  Definition PipeCfgOk (ms bps : nat) : Prop :=
    (0 < ms * bps)%nat /\ 0 <= fmtF F /\ fmtF F + 1 <= IntMul.dataLen (ms * bps).

  Lemma pipeFU_spec : forall ms bps (x : type InK),
    PipeCfgOk ms bps ->
    acceptsF (pipeFU F xlen narrow ms bps) (x @% "pkt") = true ->
    evalLetExpr (plFinish F xlen ms bps type
                   (StageValAt (plInit F xlen narrow ms bps) (plStep F ms bps) ms x)) =
    fuSpec x.
  Proof.
    intros ms bps x [Hmw [Hf Hfit]] Hacc.
    unfold acceptsF in Hacc; cbn [fuAccepts pipeFU] in Hacc.
    apply evalExpr_Or_true in Hacc.
    assert (Hfam : (reqOfV x) @% "op" @% "div" = false /\ (reqOfV x) @% "op" @% "sqrt" = false /\
                   isNarrowV (x @% "pkt" @% "op") = false /\
                   evalExpr (isQuickF type ((reqOfV x) @% "op")) = false /\
                   evalExpr (isToInt type ((reqOfV x) @% "op")) = false).
    { inversion Hacc as [? ? Ht | ? ? Hacc1]; subst; [tag_of x Ht "add"; repeat split; reflexivity |].
      inversion Hacc1 as [? ? Ht | ? ? Hacc2]; subst; [tag_of x Ht "mul"; repeat split; reflexivity |].
      inversion Hacc2 as [? ? Ht | ? ? Hacc3]; subst; [tag_of x Ht "fma"; repeat split; reflexivity | inversion Hacc3]. }
    destruct Hfam as [Hdiv [Hsqrt [Hn [Hq Hi]]]].
    rewrite (fuSpec_main x Hn); unfold mainV.
    unfold plFinish, plInit, plStep; rewrite SV_withMeta, withMetaFinish_eval.
    unfold resOut; cbn zeta.
    rewrite (Pipe_StageValAt_spec (fmtE F) (fmtF F) xlen ms bps Hmw Hf Hfit).
    rewrite fpuCompute_dispatch.
    change (reqV (decV (x @% "pkt" @% "op")) (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x")) with (reqOfV x).
    rewrite Hdiv, Hsqrt, Hq, Hi.
    reflexivity.
  Qed.

  Lemma dsFU_spec : forall (x : type InK),
    0 <= fmtF F ->
    acceptsF (dsFU F xlen narrow) (x @% "pkt") = true ->
    evalLetExpr (dsFinishL F xlen type (StageValAt (dsInitL F xlen narrow) (dsStepL F) (divSteps (fmtF F)) x)) =
    fuSpec x.
  Proof.
    intros x Hf Hacc.
    unfold acceptsF in Hacc; cbn [fuAccepts dsFU] in Hacc.
    apply evalExpr_Or_true in Hacc.
    assert (Hfam : isNarrowV (x @% "pkt" @% "op") = false /\
                   ((reqOfV x) @% "op" @% "div" = true /\ (reqOfV x) @% "op" @% "sqrt" = false \/
                    (reqOfV x) @% "op" @% "div" = false /\ (reqOfV x) @% "op" @% "sqrt" = true)).
    { inversion Hacc as [? ? Ht | ? ? Hacc1]; subst; [tag_of x Ht "div"; split; [reflexivity | left; split; reflexivity] |].
      inversion Hacc1 as [? ? Ht | ? ? Hacc2]; subst; [tag_of x Ht "sqrt"; split; [reflexivity | right; split; reflexivity] | inversion Hacc2]. }
    destruct Hfam as [Hn Hds].
    rewrite (fuSpec_main x Hn); unfold mainV.
    unfold dsFinishL, dsInitL, dsStepL; rewrite SV_withMeta, withMetaFinish_eval.
    unfold resOut; cbn zeta.
    rewrite (Ds_StageValAt_spec (fmtE F) (fmtF F) xlen Hf).
    rewrite fpuCompute_dispatch.
    change (reqV (decV (x @% "pkt" @% "op")) (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x")) with (reqOfV x).
    destruct Hds as [[Hd Hs] | [Hd Hs]]; rewrite Hd, Hs; reflexivity.
  Qed.

  (* A narrow conversion whose index names an entry writes an f register. *)
  Lemma narrow_wf : forall (x : type InK),
    evalExpr (nidxOk narrow type (x @% "pkt")) = true ->
    (evalLetExpr (cvtOutS x)) @% "res" @% "writesF" = true.
  Proof.
    intros x Hn.
    unfold nidxOk in Hn; cbn [evalExpr evalOrBinary evalBinary KindCustomInd getDefault] in Hn.
    destruct (fold_left_orb_true _ _ Hn) as [Hf | Hex]; [discriminate Hf |].
    rewrite map_map, Exists_map in Hex.
    unfold cvtOutS; cbn [evalLetExpr].
    apply narrowSel_wf; right; exact Hex.
  Qed.

  (* --- The shared narrow converter computes the spec's narrow conversion --- *)

  (* A narrow format: well-formed, and no wider than the own format. *)
  Definition FmtNar (G : FpFmt) : Prop :=
    2 <= fmtE G /\ 0 <= fmtF G /\ fmtF G + 1 <= 2 ^ (fmtE G + 2) /\ fmtE G <= fmtE F /\ fmtF G <= fmtF F.
  (* The own format. *)
  Definition FmtOwn : Prop := 0 <= fmtE F /\ 0 <= fmtF F /\ fmtF F + 1 < 2 ^ (fmtE F - 1).

  (* Compare these by name: unfolding them is never needed below, and is very slow. *)
  Local Strategy opaque [cvtPost cvtPre cvtWiden cvtWideFin cvtFF fpUnpack fpUnbox fpBox].

  (* The spec's block for one format, from the results of its two converters. *)
  Definition nbE (G : FpFmt) (toN : bool) (oF : type (FpOutK (fmtE F) (fmtF F))) (oN : type (FpOutK (fmtE G) (fmtF G)))
    : LetExpr type (FpuResK F xlen) :=
    LetE isFrom : Bool         <- Not (Var type Bool toN) ;
    LetE rF     : Bit (fmtW F) <- ##oF`"res" ;
    LetE rN     : Bit (fmtW G) <- ##oN`"res" ;
    RetE (STRUCT {
      "res"     ::= ITE (#isFrom) (#rF) (fpBox F type G (#rN)) ;
      "xres"    ::= @cst type xlen 0 ;
      "flags"   ::= ITE (#isFrom) (##oF`"flags") (##oN`"flags") ;
      "writesF" ::= Const type Bool true
    } : Expr type (FpuResK F xlen)).

  Lemma narrowBlock_eval : forall G (toN : bool) (rm : bits 3) (a : bits (fmtW F)),
    evalLetExpr (narrowBlock true F xlen type G toN rm a) =
    evalLetExpr (nbE G toN
      (evalLetExpr (cvtFF true (fmtE G) (fmtF G) (fmtE F) (fmtF F) type rm (evalExpr (fpUnbox F type G a))))
      (evalLetExpr (cvtFF true (fmtE F) (fmtF F) (fmtE G) (fmtF G) type rm a))).
  Proof. intros; reflexivity. Qed.

  Lemma cvtFin_eval : forall (toN : bool) (rm : bits 3) (p : type (CvtWideK (fmtE F) (fmtF F))) (n : type (NarrowOutK F)),
    evalLetExpr (cvtFin F xlen type toN rm (p ,, (n ,, tt))) =
    evalExpr (cvtFinE F xlen type toN (evalLetExpr (cvtPost true (fmtE F) (fmtF F) type rm
      (evalLetExpr (cvtWideFin (fmtE F) (fmtF F) type p)))) n).
  Proof. intros; reflexivity. Qed.

  Lemma cvtToOut_eval : forall G (rm : bits 3) (ua : type (FpUnpK (fmtE F) (fmtF F))),
    evalLetExpr (cvtToOut F type G rm ua) =
    evalLetExpr (boxOut F type G (evalLetExpr (cvtPost true (fmtE G) (fmtF G) type rm
      (evalLetExpr (cvtPre true (fmtE F) (fmtF F) (fmtE G) (fmtF G) type ua))))).
  Proof. intros; reflexivity. Qed.

  Lemma cvtFromPre_eval : forall G (a : bits (fmtW F)),
    evalLetExpr (cvtFromPre F type G a) =
    evalLetExpr (cvtWiden true (fmtE G) (fmtF G) (fmtE F) (fmtF F) type
      (evalLetExpr (fpUnpack true (fmtE G) (fmtF G) type (evalExpr (fpUnbox F type G a))))).
  Proof. intros; reflexivity. Qed.

  (* The record plumbing, for any results of the two converters. *)
  Lemma cvtFinE_nb : forall G (toN : bool) (oF : type (FpOutK (fmtE F) (fmtF F))) (oN : type (FpOutK (fmtE G) (fmtF G))),
    evalExpr (cvtFinE F xlen type toN oF (evalLetExpr (boxOut F type G oN))) = evalLetExpr (nbE G toN oF oN).
  Proof. intros G toN oF oN; destruct toN; reflexivity. Qed.

  (* One format: its values through `cvtFin` are the spec's converter pair for that format. *)
  Lemma narrowBlock_shared : forall G (toN : bool) (rm : bits 3) (a : bits (fmtW F)), FmtOwn -> FmtNar G ->
    evalLetExpr (cvtFin F xlen type toN rm
      (evalLetExpr (cvtFromPre F type G a) ,,
       (evalLetExpr (cvtToOut F type G rm (evalLetExpr (fpUnpack true (fmtE F) (fmtF F) type a))) ,, tt))) =
    evalLetExpr (narrowBlock true F xlen type G toN rm a).
  Proof.
    intros G toN rm a [HeF [HfF HpF]] [HeG [HfG [HpG [Hee Hff]]]].
    rewrite cvtFin_eval, narrowBlock_eval, cvtToOut_eval, cvtFromPre_eval.
    rewrite (cvtPre_widen_unpack (fmtE G) (fmtF G) (fmtE F) (fmtF F) HeG HfG HpG Hee Hff HpF).
    rewrite (cvtFF_split (fmtE G) (fmtF G) (fmtE F) (fmtF F) HeF HfG HfF).
    rewrite (cvtFF_split (fmtE F) (fmtF F) (fmtE G) (fmtF G) ltac:(lia) HfF HfG).
    apply cvtFinE_nb.
  Qed.

  Lemma cvtSel_spec : forall (toN : bool) (rm : bits 3) (a : bits (fmtW F)) (nidx : bits (NIdxSz narrow))
    (gs : list FpFmt) (k : nat) (acc : type (CvtSelK F)) (accS : type (FpuResK F xlen)),
    FmtOwn -> Forall FmtNar gs ->
    (evalLetExpr (cvtFin F xlen type toN rm acc) = accS \/
     Exists (fun j : nat => evalExpr (Eq (Var type (Bit (NIdxSz narrow)) nidx) (cst (NIdxSz narrow) (Z.of_nat j))) = true)
            (seq k (length gs))) ->
    evalLetExpr (cvtFin F xlen type toN rm
      (evalLetExpr (cvtSel F narrow type rm a (evalLetExpr (fpUnpack true (fmtE F) (fmtF F) type a)) nidx gs k acc))) =
    evalLetExpr (narrowSel true F xlen narrow type toN rm a nidx gs k accS).
  Proof.
    intros toN rm a nidx gs; induction gs as [| G rest IH]; intros k acc accS HF HG H.
    - destruct H as [H | H]; [exact H | inversion H].
    - cbn [cvtSel narrowSel evalLetExpr]; inversion HG as [| ? ? HG1 HG2]; subst.
      apply IH; [exact HF | exact HG2 |].
      cbn [length seq] in H.
      repeat match goal with |- context [evalExpr (ITE ?c ?t ?el)] =>
        change (evalExpr (ITE c t el)) with (if evalExpr c then evalExpr t else evalExpr el) end.
      destruct (evalExpr (Eq (Var type (Bit (NIdxSz narrow)) nidx) (cst (NIdxSz narrow) (Z.of_nat k)))) eqn:E.
      + left; exact (narrowBlock_shared G toN rm a HF HG1).
      + destruct H as [H | H]; [left; exact H |].
        apply Exists_cons in H; destruct H as [H | H]; [rewrite H in E; discriminate E | right; exact H].
  Qed.

  Lemma cvtOut_spec : forall (x : type InK), FmtOwn -> Forall FmtNar narrow ->
    evalExpr (nidxOk narrow type (x @% "pkt")) = true ->
    evalLetExpr (cvtOut F xlen narrow type x) = evalLetExpr (cvtOutS x).
  Proof.
    intros x HF HN Hn.
    unfold nidxOk in Hn; cbn [evalExpr evalOrBinary evalBinary KindCustomInd getDefault] in Hn.
    destruct (fold_left_orb_true _ _ Hn) as [Hf | Hex]; [discriminate Hf |].
    rewrite map_map, Exists_map in Hex.
    unfold cvtOut, cvtOutS; cbn [evalLetExpr].
    erewrite cvtSel_spec; [reflexivity | exact HF | exact HN | right; exact Hex].
  Qed.

  Lemma quickOut_eval : forall (x : type InK),
    evalLetExpr (quickOut F xlen wlen narrow type x) =
    if isNarrowV (x @% "pkt" @% "op") then evalLetExpr (cvtOut F xlen narrow type x)
    else (let q := evalLetExpr (quickFSpec true (fmtE F) (fmtF F) xlen wlen type (reqOfV x)) in
          (x @% "pkt" @% "rd" ,, ((q @% "res" ,, (Zmod.zero ,, (q @% "flags" ,, (true ,, tt)))) ,, tt))).
  Proof. intros x; unfold quickOut; cbn [evalLetExpr]; reflexivity. Qed.

  Lemma quickFU_spec : forall (x : type InK), FmtOwn -> Forall FmtNar narrow ->
    acceptsF (quickFU F xlen wlen narrow) (x @% "pkt") = true ->
    evalLetExpr (quickOut F xlen wlen narrow type x) = fuSpec x /\ (fuSpec x) @% "res" @% "writesF" = true.
  Proof.
    intros x HFn HNn Hacc.
    unfold acceptsF in Hacc; cbn [fuAccepts quickFU] in Hacc.
    apply evalExpr_Or_true in Hacc.
    rewrite quickOut_eval.
    assert (Hmain : forall k, In k ["minmax"; "sgnj"; "cvtIF"; "round"] ->
            Zmod.eqb (x @% "pkt" @% "op").(Snd) (Zmod.of_Z _ (famTag narrow k)) = true ->
            (if isNarrowV (x @% "pkt" @% "op") then evalLetExpr (cvtOut F xlen narrow type x)
             else (let q := evalLetExpr (quickFSpec true (fmtE F) (fmtF F) xlen wlen type (reqOfV x)) in
                   (x @% "pkt" @% "rd" ,, ((q @% "res" ,, (Zmod.zero ,, (q @% "flags" ,, (true ,, tt)))) ,, tt)))) = fuSpec x /\
            (fuSpec x) @% "res" @% "writesF" = true).
    { intros k Hk Ht.
      assert (Hfam : isNarrowV (x @% "pkt" @% "op") = false /\ opWritesXV (x @% "pkt" @% "op") = false /\
                     (reqOfV x) @% "op" @% "div" = false /\ (reqOfV x) @% "op" @% "sqrt" = false /\
                     evalExpr (isQuickF type ((reqOfV x) @% "op")) = true).
      { destruct x as [[[d t] pk] xr]; cbn [Snd Fst] in Ht.
        change (Zmod.eqb t (Zmod.of_Z _ (famTag narrow k)) = true) in Ht; apply Zmod.eqb_eq in Ht; subst t.
        destruct Hk as [<- | [<- | [<- | [<- | []]]]]; repeat split; reflexivity. }
      destruct Hfam as [Hn [Hwx [Hdiv [Hsqrt Hq]]]].
      rewrite Hn, (fuSpec_main x Hn); unfold mainV; rewrite Hwx.
      rewrite fpuCompute_dispatch.
      change (reqV (decV (x @% "pkt" @% "op")) (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x")) with (reqOfV x).
      rewrite Hdiv, Hsqrt, Hq.
      split; reflexivity. }
    inversion Hacc as [? ? Ht | ? ? Hacc1]; subst; [apply (Hmain "minmax"); [cbn; tauto | exact Ht] |].
    inversion Hacc1 as [? ? Ht | ? ? Hacc2]; subst; [apply (Hmain "sgnj"); [cbn; tauto | exact Ht] |].
    inversion Hacc2 as [? ? Ht | ? ? Hacc3]; subst; [apply (Hmain "cvtIF"); [cbn; tauto | exact Ht] |].
    inversion Hacc3 as [? ? Ht | ? ? Hacc4]; subst; [apply (Hmain "round"); [cbn; tauto | exact Ht] |].
    inversion Hacc4 as [? ? Ht | ? ? Hacc5]; subst; [| inversion Hacc5].
    apply evalExpr_And_true in Ht.
    inversion Ht as [| ? ? Hop Ht1]; subst; clear Ht.
    inversion Ht1 as [| ? ? Hidx _]; subst; clear Ht1.
    assert (Hn : isNarrowV (x @% "pkt" @% "op") = true) by (rewrite isNarrow_pkt; exact Hop).
    rewrite Hn, (cvtOut_spec x HFn HNn Hidx), (fuSpec_narrow x Hn); split; [reflexivity |].
    apply narrow_wf; exact Hidx.
  Qed.

  (* The families executed by the fus write an f register. *)
  Lemma tag_wf : forall (pkt : type PktK) k, In k ["add"; "mul"; "fma"; "div"; "sqrt"; "minmax"; "sgnj"; "cvtIF"; "round"] ->
    Zmod.eqb (pkt @% "op").(Snd) (Zmod.of_Z _ (famTag narrow k)) = true ->
    opWritesXV (pkt @% "op") = false /\ isNarrowV (pkt @% "op") = false.
  Proof.
    intros [[d t] pk] k Hk Ht; cbn [Snd Fst] in Ht.
    change (Zmod.eqb t (Zmod.of_Z _ (famTag narrow k)) = true) in Ht; apply Zmod.eqb_eq in Ht; subst t.
    destruct Hk as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]]]; split; reflexivity.
  Qed.

  (* The integer result and flags of an operation whose result goes to an integer register. *)
  (* The integer result and flags of an input, by the core's `toIntSpec`: the reference that the
   * hardware's `intOutOfT` is proved equal to (`stOut_stOf` in `ImplFpuLemmas.v`). *)
  Definition intOutOf (ty : Kind -> Type) (inp : ty InK) : LetExpr ty (IntOutK xlen) :=
    LETE req : FpReqK (fmtE F) (fmtF F) xlen <- reqOf F xlen narrow ty inp ;
    toIntSpec true (fmtE F) (fmtF F) xlen wlen ty req.

  Lemma intOut_spec : forall (x : type InK),
    opWritesXV (x @% "pkt" @% "op") = true ->
    (fuSpec x) @% "res" @% "writesF" = false /\
    (evalLetExpr (intOutOf type x)) @% "xres" = (fuSpec x) @% "res" @% "xres" /\
    (evalLetExpr (intOutOf type x)) @% "flags" = (fuSpec x) @% "res" @% "flags".
  Proof.
    intros x Hw.
    assert (Hfam : exists k, In k ["cvtFI"; "cmp"; "fclass"] /\ Zmod.eqb (x @% "pkt" @% "op").(Snd) (Zmod.of_Z _ (famTag narrow k)) = true).
    { unfold opWritesXV, opWritesXE in Hw; apply evalExpr_Or_true in Hw.
      inversion Hw as [? ? Ht | ? ? Hw1]; subst; [exists "cvtFI"; split; [cbn; tauto | exact Ht] |].
      inversion Hw1 as [? ? Ht | ? ? Hw2]; subst; [exists "cmp"; split; [cbn; tauto | exact Ht] |].
      inversion Hw2 as [? ? Ht | ? ? Hw3]; subst; [exists "fclass"; split; [cbn; tauto | exact Ht] | inversion Hw3]. }
    destruct Hfam as [k [Hk Ht]].
    assert (Hfl : isNarrowV (x @% "pkt" @% "op") = false /\
                  (reqOfV x) @% "op" @% "div" = false /\ (reqOfV x) @% "op" @% "sqrt" = false /\
                  evalExpr (isQuickF type ((reqOfV x) @% "op")) = false /\
                  evalExpr (isToInt type ((reqOfV x) @% "op")) = true).
    { clear Hw; destruct x as [[[d t] pk] xr]; cbn [Snd Fst] in Ht.
      change (Zmod.eqb t (Zmod.of_Z _ (famTag narrow k)) = true) in Ht; apply Zmod.eqb_eq in Ht; subst t.
      destruct Hk as [<- | [<- | [<- | []]]]; repeat split; reflexivity. }
    destruct Hfl as [Hn [Hdiv [Hsqrt [Hq Hi]]]].
    rewrite (fuSpec_main x Hn); unfold mainV; rewrite Hw.
    rewrite fpuCompute_dispatch.
    change (reqV (decV (x @% "pkt" @% "op")) (x @% "rm") (x @% "a") (x @% "b") (x @% "c") (x @% "x")) with (reqOfV x).
    rewrite Hdiv, Hsqrt, Hq, Hi.
    split; [reflexivity | split; reflexivity].
  Qed.

  (* ---------------------------------------------------------------------------
   * 4. FU CORRECTNESS
   * --------------------------------------------------------------------------- *)

  Definition AllAcc (L : FU) (xs : list (type InK)) : Prop :=
    Forall (fun x : type InK => acceptsF L (x @% "pkt") = true) xs.

  Lemma AllAcc_app1 : forall L xs (x : type InK), AllAcc L xs -> acceptsF L (x @% "pkt") = true -> AllAcc L (xs ++ [x]).
  Proof. intros; apply Forall_app; split; [assumption | constructor; [assumption | constructor]]. Qed.

  Section PipeFUOk.
    Variable ms bps : nat.
    Local Abbreviation L := (pipeFU F xlen narrow ms bps).
    Local Abbreviation SK := (WithMetaK (PipeStateK (fmtE F) (fmtF F) (ms * bps))).
    Local Abbreviation MKT := (WithMetaK (FmaMidK (fmtE F) (fmtF F))).
    Local Abbreviation init := (plInit F xlen narrow ms bps).
    Local Abbreviation step := (plStep F ms bps).
    Local Abbreviation mid := (plMid F ms bps).

    (* What the register between the two finish steps holds for an input. *)
    Definition midOf (x : type InK) : type MKT := evalLetExpr (mid type (StageValAt init step ms x)).

    Lemma plPost_plMid : PipeCfgOk ms bps -> forall (s : type SK),
      evalLetExpr (plPost F xlen type (evalLetExpr (mid type s))) = evalLetExpr (plFinish F xlen ms bps type s).
    Proof.
      intros [Hmw [Hf Hfit]] [m [sv []]].
      change (evalLetExpr (mid type (m ,, (sv ,, tt))))
        with ((m ,, (evalLetExpr (pipeMid (fmtE F) (fmtF F) ms bps type sv) ,, tt)) : type MKT).
      unfold plPost, plFinish; rewrite !withMetaFinish_eval.
      rewrite (pipePost_pipeMid (fmtE F) (fmtF F) ms bps Hf sv); reflexivity.
    Qed.

    (* The unit holds `zs ++ ys`: `ys` in the multiplier pipeline, `zs` (at most one, the oldest) in
     * the register after it. *)
    Definition pipeFUView : FUView L := mkFUView L
      (fun s xs => exists ys zs, xs = zs ++ ys /\
         PipeHolds InK SK init step 0 ms s.(Fst) ys /\
         match fifoVal s.(Snd).(Fst) with
         | None => zs = []
         | Some m => exists z, zs = [z] /\ m = midOf z
         end /\
         AllAcc L xs)
      (fun s => fifoVal s.(Snd).(Fst) <> None)
      (fun s => fifoVal s.(Fst).(Fst) = None).

    Ltac lift0 H :=
      match type of H with evalActionPropGen ?env _ _ _ =>
        apply (proj1 (@evalActionPropGen_liftAction_child0Path "fma" _ [fifoTree 1 MKT] _ env _ _ _ _)) in H end.
    Ltac lift1 H :=
      match type of H with evalActionPropGen ?env _ _ _ =>
        apply (proj1 (@evalActionPropGen_liftAction_child1Path "fma" _ _ [] _ env _ _ _ _ _)) in H end.

    Lemma pipeFU_ok : PipeCfgOk ms bps -> FUOk L pipeFUView.
    Proof.
      intros Hcfg.
      constructor; cbn [lvHolds lvReady lvCanEnq pipeFUView fuCanEnq fuEnq fuFirst fuDeq fuRules pipeFU fuTree pipeTree].
      - (* init *)
        intros [sp [[[e0 []] [sz []]] []]] Hi; cbn [pipeTree InitStateConsistent] in Hi.
        destruct Hi as [Hp [Hq _]]; cbn in Hq; destruct Hq as [_ [Hsz _]].
        exists [], []; split; [reflexivity | split; [apply PipeHolds_init; exact Hp | split; [| constructor]]].
        cbn [Fst Snd]; rewrite fifoVal_empty; [reflexivity | unfold fifo1_size; cbn [Fst Snd] in *; rewrite Hsz; reflexivity].
      - (* canEnq *)
        intros env [sp [sq []]] Q H.
        lift0 H; rewrite evalActionPropGen_pipeCanEnq in H.
        eexists; split; [exact H | apply pipeCanEnq_empty].
      - (* enq *)
        intros env [sp [sq []]] xs x Q [ys [zs [Hxs [Hh [Hz Ha]]]]] Hc Hx H; cbn [Fst Snd] in *.
        lift0 H.
        destruct (pipeEnq_fwd _ _ _ _ _ sp ys x _ Hh Hc H) as [sp' [HQ Hh']].
        exists (sp' ,, (sq ,, tt)); split; [exact HQ |].
        exists (ys ++ [x]), zs; split; [rewrite Hxs, app_assoc; reflexivity |].
        split; [exact Hh' | split; [exact Hz | apply AllAcc_app1; assumption]].
      - (* first *)
        intros env [sp [sq []]] xs Q [ys [zs [Hxs [Hh [Hz Ha]]]]] H; cbn [Fst Snd] in *.
        unfold pipeFirst in H; cbn [evalActionPropGen] in H.
        lift1 H; rewrite evalActionPropGen_fifo_first in H.
        cbn [evalActionPropGen] in H; rewrite evalActionPropGen_toAction in H; cbn [evalActionPropGen] in H.
        eexists; split; [exact H |].
        destruct (bits1_cases (fifo1_size sq)) as [Hs | Hs]; rewrite Hs.
        + change (Zmod.eqb (Zmod.of_Z 2 0) (Zmod.of_Z 2 0)) with true.
          intros Hv; change (false = true) in Hv; discriminate Hv.
        + change (Zmod.eqb (Zmod.of_Z 2 1) (Zmod.of_Z 2 0)) with false; intros _.
          rewrite (fifoVal_full sq Hs) in Hz |- *; destruct Hz as [z [-> Hm]].
          exists z, ys; split; [exact Hxs | split; [| discriminate]].
          change (evalLetExpr (plPost F xlen type (fifo1_elem sq)) = fuSpec z).
          rewrite Hm; unfold midOf; rewrite (plPost_plMid Hcfg).
          rewrite Hxs in Ha; inversion Ha; subst; apply pipeFU_spec; assumption.
      - (* deq *)
        intros env [sp [sq []]] x xs Q [ys [zs [Hxs [Hh [Hz Ha]]]]] Hr H; cbn [Fst Snd] in *.
        lift1 H; rewrite evalActionPropGen_fifo_deq in H.
        destruct (bits1_cases (fifo1_size sq)) as [Hs | Hs]; [rewrite (fifoVal_empty sq Hs) in Hr; contradiction |].
        rewrite Hs in H; change (Zmod.eqb (Zmod.of_Z 2 1) (Zmod.of_Z 2 0)) with false in H; cbn [negb] in H.
        eexists; split; [exact H |].
        rewrite (fifoVal_full sq Hs) in Hz; destruct Hz as [z [-> _]].
        injection Hxs as _ ->.
        exists ys, []; split; [reflexivity | split; [exact Hh | split; [| inversion Ha; assumption]]].
        cbn [Fst Snd]; rewrite fifoVal_empty by reflexivity; reflexivity.
      - (* rules *)
        intros env r [sp [sq []]] xs Q Hin [ys [zs [Hxs [Hh [Hz Ha]]]]] H; cbn [Fst Snd] in *.
        apply in_app_or in Hin; destruct Hin as [Hin | [<- | []]].
        + (* a multiplier stage advances *)
          apply in_map_iff in Hin; destruct Hin as [r' [<- Hin]].
          lift0 H.
          destruct (pipeRules_fwd _ _ _ _ ms 0 r' sp ys _ Hin Hh H) as [sp' [HQ Hh']].
          exists (sp' ,, (sq ,, tt)); split; [exact HQ |].
          exists ys, zs; split; [exact Hxs | split; [exact Hh' | split; assumption]].
        + (* the oldest result moves into the register *)
          unfold pipeXfer in H; cbn [evalActionPropGen] in H.
          lift0 H.
          destruct (pipeFirst_fwd _ _ _ _ _ _ _ sp ys _ Hh H) as [h [H1 Hhd]].
          cbv beta in H1; cbn [evalActionPropGen] in H1.
          lift1 H1; rewrite evalActionPropGen_fifo_isFull in H1.
          cbv beta in H1; cbn [evalActionPropGen] in H1.
          match type of H1 with (if ?c then _ else _) => destruct c eqn:Hc end.
          * change (andb (andb true (h @% "valid")) (negb (Zmod.eqb (fifo1_size sq) (Zmod.of_Z 2 1))) = true) in Hc.
            apply andb_true_iff in Hc; destruct Hc as [Hv Hnf]; cbn [andb] in Hv.
            destruct (bits1_cases (fifo1_size sq)) as [Hs | Hs]; [| rewrite Hs in Hnf; discriminate Hnf].
            rewrite (fifoVal_empty sq Hs) in Hz; subst zs.
            destruct (Hhd Hv) as [y [ys' [-> [Hd Hrdy]]]].
            cbn [evalActionPropGen] in H1.
            lift1 H1; rewrite evalActionPropGen_fifo_enq in H1.
            rewrite Hs in H1; change (Zmod.eqb (Zmod.of_Z 2 0) (Zmod.of_Z 2 1)) with false in H1; cbn [negb] in H1.
            cbv beta in H1; lift0 H1.
            destruct (pipeDeq_fwd _ _ _ _ _ sp y ys' _ Hh Hrdy H1) as [sp' [H2 Hh']].
            cbn [evalActionPropGen] in H2.
            eexists; split; [eapply Q_zero; exact H2 |].
            exists ys', [y]; split; [exact Hxs | split; [exact Hh' | split; [| exact Ha]]].
            cbn [Fst Snd]; rewrite fifoVal_full by reflexivity.
            exists y; split; [reflexivity |]; unfold fifo1_elem, mkFifo1; cbn [Fst Snd].
            exact Hd.
          * cbn [evalActionPropGen] in H1.
            eexists; split; [eapply Q_zero; exact H1 |].
            exists ys, zs; split; [exact Hxs | split; [exact Hh | split; assumption]].
    Qed.
  End PipeFUOk.

  Lemma IterHolds_single : forall InpK StateK n numStepsFn initFn stepFn s (x : type InpK) xs,
    IterHolds InpK StateK n numStepsFn initFn stepFn s (x :: xs) -> xs = [].
  Proof.
    intros InpK StateK n numStepsFn initFn stepFn s x xs [[_ H] | [y [m [H _]]]]; [discriminate | injection H; auto].
  Qed.

  Lemma iterCanEnq_idle : forall StateK n (s : TreeState ElemState (stagedIterTree StateK n)),
    negb (s @% "busy") = true -> s @% "busy" = false.
  Proof. intros StateK n s H; destruct (s @% "busy"); [discriminate | reflexivity]. Qed.

  Section DsFUOk.
    Local Abbreviation L := (dsFU F xlen narrow).
    Local Abbreviation n := (divSteps (fmtF F)).
    Local Abbreviation SK := (WithMetaK (DsStateK (fmtE F) (fmtF F))).

    Definition dsFUView : FUView L := mkFUView L
      (fun s xs => IterHolds InK SK n (dsSteps F xlen narrow) (dsInitL F xlen narrow) (dsStepL F) s xs /\ AllAcc L xs)
      (fun s => IterReady SK n s)
      (fun s => s @% "busy" = false).

    Lemma ds_target : forall x, IterTargetSteps InK n (dsSteps F xlen narrow) x = n.
    Proof. intros x; unfold IterTargetSteps, dsSteps; cbn [evalLetExpr evalExpr]; apply iterStepsSz_unsigned_nat; lia. Qed.

    Lemma dsFU_ok : 0 <= fmtF F -> FUOk L dsFUView.
    Proof.
      intros Hf.
      constructor; cbn [lvHolds lvReady lvCanEnq dsFUView fuCanEnq fuEnq fuFirst fuDeq fuRules dsFU fuTree].
      - intros s Hi; split; [apply IterHolds_init; exact Hi | constructor].
      - intros env s Q H; rewrite evalActionPropGen_iterCanEnq in H.
        eexists; split; [exact H | apply iterCanEnq_idle].
      - intros env s xs x Q [Hh Ha] Hc Hx H.
        destruct (iterEnq_fwd _ _ _ _ _ _ s xs x Q Hh Hc H) as [s' [HQ Hh']].
        exists s'; split; [exact HQ | split; [exact Hh' | apply AllAcc_app1; assumption]].
      - intros env s xs Q [Hh Ha] H.
        destruct (iterFirst_fwd _ _ _ _ _ _ _ _ s xs Q Hh H) as [o [HQ Ho]].
        exists o; split; [exact HQ |]; intros Hv.
        destruct (Ho Hv) as [x [-> [Hd Hr]]].
        exists x, []; split; [reflexivity | split; [| exact Hr]].
        rewrite Hd, ds_target; inversion Ha; subst; apply dsFU_spec; assumption.
      - intros env s x xs Q [Hh Ha] Hr H.
        pose proof (IterHolds_single _ _ _ _ _ _ _ _ _ Hh) as ->.
        destruct (iterDeq_fwd _ _ _ _ _ _ s x Q Hh Hr H) as [s' [HQ Hh']].
        exists s'; split; [exact HQ | split; [exact Hh' | constructor]].
      - intros env r s xs Q Hr [Hh Ha] H.
        destruct Hr as [<- | []].
        destruct (iterStep_fwd _ _ _ _ _ _ s xs Q Hh H) as [s' [HQ Hh']].
        exists s'; split; [exact HQ | split; assumption].
    Qed.
  End DsFUOk.

  Section QuickFUOk.
    Local Abbreviation L := (quickFU F xlen wlen narrow).

    Definition quickFUView : FUView L := mkFUView L
      (fun s xs => match fifoVal s with
                   | None => xs = []
                   | Some o => exists x, xs = [x] /\ o = fuSpec x
                   end)
      (fun s => fifoVal s <> None)
      (fun s => fifoVal s = None).

    Lemma quickFU_ok : FmtOwn -> Forall FmtNar narrow -> FUOk L quickFUView.
    Proof.
      intros HFn HNn.
      constructor; cbn [lvHolds lvReady lvCanEnq quickFUView fuCanEnq fuEnq fuFirst fuDeq fuRules quickFU fuTree].
      - intros [[e []] [sz []]] Hi; cbn in Hi; destruct Hi as [_ [Hsz _]].
        rewrite fifoVal_empty; [reflexivity | unfold fifo1_size; cbn [Fst Snd] in *; rewrite Hsz; reflexivity].
      - intros env s Q H; cbn [evalActionPropGen] in H; rewrite evalActionPropGen_fifo_isFull in H; cbn [evalActionPropGen] in H.
        eexists; split; [exact H | apply pipeCanEnq_empty].
      - intros env s xs x Q Hh Hc Hx H.
        cbn [evalActionPropGen] in H; rewrite evalActionPropGen_toAction, evalActionPropGen_fifo_enq in H.
        rewrite (fifoVal_None_size _ Hc) in H.
        change (Zmod.eqb (Zmod.of_Z 2 0) (Zmod.of_Z 2 1)) with false in H; cbn [negb] in H.
        eexists; split; [exact H |].
        rewrite Hc in Hh; subst xs.
        rewrite fifoVal_full by reflexivity.
        exists x; split; [reflexivity |]; unfold fifo1_elem, mkFifo1; cbn [Fst Snd].
        apply quickFU_spec; [exact HFn | exact HNn | exact Hx].
      - intros env s xs Q Hh H; rewrite evalActionPropGen_fifo_first in H.
        eexists; split; [exact H |].
        destruct (bits1_cases (fifo1_size s)) as [Hs | Hs]; rewrite Hs.
        + change (Zmod.eqb (Zmod.of_Z 2 0) (Zmod.of_Z 2 0)) with true; cbn; discriminate.
        + change (Zmod.eqb (Zmod.of_Z 2 1) (Zmod.of_Z 2 0)) with false; intros _.
          rewrite (fifoVal_full s Hs) in Hh |- *; destruct Hh as [x [-> Hx]].
          exists x, []; split; [reflexivity | split; [exact Hx | discriminate]].
      - intros env s x xs Q Hh Hr H; rewrite evalActionPropGen_fifo_deq in H.
        destruct (bits1_cases (fifo1_size s)) as [Hs | Hs]; [rewrite (fifoVal_empty s Hs) in Hr; contradiction |].
        rewrite Hs in H; change (Zmod.eqb (Zmod.of_Z 2 1) (Zmod.of_Z 2 0)) with false in H; cbn [negb] in H.
        eexists; split; [exact H |].
        rewrite (fifoVal_full s Hs) in Hh; destruct Hh as [y [Hy _]]; injection Hy as _ ->.
        rewrite fifoVal_empty by reflexivity; reflexivity.
      - intros env r s xs Q [].
    Qed.
  End QuickFUOk.

  (* ---------------------------------------------------------------------------
   * 5. THE STANDARD FUS
   * --------------------------------------------------------------------------- *)

  Record FUP := mkFUP { fuL : FU ; fuV : FUView fuL }.

  Definition fpuFUsP (ms bps : nat) : list FUP :=
    [ mkFUP _ (pipeFUView ms bps) ; mkFUP _ quickFUView ; mkFUP _ dsFUView ].

  Lemma fpuFUsP_fus : forall ms bps, map fuL (fpuFUsP ms bps) = fpuFUs F xlen wlen narrow ms bps.
  Proof. intros; reflexivity. Qed.

  Lemma fpuFUsP_ok : forall ms bps, PipeCfgOk ms bps -> FmtOwn -> Forall FmtNar narrow ->
    Forall (fun p => FUOk (fuL p) (fuV p)) (fpuFUsP ms bps).
  Proof.
    intros ms bps Hc HO HNn; pose proof Hc as [_ [Hf _]].
    unfold fpuFUsP.
    constructor; [apply pipeFU_ok; exact Hc |].
    constructor; [apply quickFU_ok; [exact HO | exact HNn] |].
    constructor; [apply dsFU_ok; exact Hf | constructor].
  Qed.
End FUProof.
