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
 * The relation behind the FPU interface contract (`RelFpu.v`; the contract is `FpuContract.v`).
 *
 * The ghost `g` lists, in program (issue) order, the operations the impl has accepted since a
 * base spec state `sigma`:
 *   `EExec x i done`   an f-result instruction with fu input `x` (operands read at issue),
 *                      fu `i`; `done` once its result has left the fu;
 *   `EInt x ph`        an integer-result instruction with input `x`: latched (`IStaged`: not
 *                      computed yet, its flags are still owed), queued (`IQueued`: computed,
 *                      flags applied, result in the queue), or collected by the parent (`IColl`);
 *   `ELoad rd ov`      an FP load to `rd` (`ov = None` until the data arrives);
 *   `EWrite rd v`, `EFrm v`, `EFflags v`, `EFcsr v`, `EFs v`   writes.
 * `entrySem e s` is the spec effect of `e`; `tau = foldSem g sigma` replays the whole ghost: it
 * is the spec state with every accepted operation applied.
 *
 * `RelC g A p lp ib Ls sigma` (impl arch state `A`, scoreboard `p` / `lp` / `ib`, fus `Ls`):
 * - every recorded operand that the operation reads is what the spec would read at that point
 *   (`Cons`, `readEq`); an operand it does not read may be stale, and does not affect the result;
 * - impl registers with no f-result operation in flight equal `tau`'s (a register reserved by a
 *   load keeps its value in both until the fill); `frm`, `fs` equal `tau`'s; `fflags` of `tau`
 *   is the impl's ORed with the flags of the pending f-result operations and of the latched
 *   integer-result operation;
 * - `pend` / `lpend` are exactly the pending FP writers / loads; the uncollected integer-result
 *   operations are, in issue order, the results in the queue and then the latched one (`IntRel`);
 * - fu `i` holds the pending operations routed to it, oldest first;
 * - a pending writer of `r` is followed by no write or read of `r` (`NLT`).
 *
 * The preservation lemmas `relC_*` say how each interface action and internal rule extends or
 * updates the ghost.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool Arith.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics Composition Theorems HelperLemmas.
From Common Require Import Util.
From Fpu Require Import FpCore FpuArch SpecFpu FpuFU ImplFpu.
From Fpu Require Import FpuArchLemmas SpecFpuLemmas FpuFUProof BitVecLemmas ImplFpuLemmas.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope guru_scope.
Local Open Scope list_scope.

Lemma Zmod_eqb_neq : forall m (a b : Zmod m), a <> b -> Zmod.eqb a b = false.
Proof. intros m a b H; destruct (Zmod.eqb_spec a b); [contradiction | reflexivity]. Qed.

Section RelFpu.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Local Abbreviation ISK := (IntStK (fmtW F) narrow).
  Variable nint : nat.

  Local Abbreviation InK := (FUInK F xlen narrow).
  Local Abbreviation St := (ArchSt flen).

  (* ===========================================================================
   * 1. GHOST ENTRIES AND THEIR SEMANTICS
   * =========================================================================== *)

  (* The phase of an integer-result operation. *)
  Inductive IntPh := IStaged | IQueued | IColl.

  Inductive Entry :=
  | EExec (x : type InK) (fu : nat) (done : bool)
  | ELoad (rd : bits FprIdxSz) (ov : option (bits flen))
  | EWrite (rd : bits FprIdxSz) (v : bits flen)
  | EFrm (v : bits 3)
  | EFflags (v : bits 5)
  | EFcsr (v : bits 8)
  | EFs (v : bits 2)
  | EInt (x : type InK) (ph : IntPh).

  Definition resOf (x : type InK) : type (FpuResK F xlen) := (fuSpec F xlen wlen narrow x) @% "res".
  Definition rdOf (x : type InK) : bits FprIdxSz := pktRd (x @% "pkt").
  Definition wfX (x : type InK) : bool := (resOf x) @% "writesF".

  Definition entrySem (e : Entry) (s : St) : St :=
    match e with
    | EExec x _ _ => applyRes F xlen s (rdOf x) (resOf x)
    | ELoad rd (Some v) => writeSem F s rd v
    | ELoad _ None => archSetFs flen s dirtyZ
    | EWrite rd v => writeSem F s rd v
    | EFrm v => frmWriteSem F s v
    | EFflags v => fflagsWriteSem F s v
    | EFcsr v => fcsrWriteSem F s v
    | EFs v => fsWriteSem F s v
    | EInt x _ => archSetFs flen (archSetFflags flen s (Zmod.or (archFflags flen s) ((resOf x) @% "flags"))) dirtyZ
    end.

  Definition foldSem (g : list Entry) (s : St) : St := fold_left (fun s e => entrySem e s) g s.

  (* An input with the operands its operation does not read set to zero. *)
  Definition maskInp (x : type InK) : type InK :=
    (x @% "pkt" ,, (x @% "rm" ,,
     (maskV F (usesRs1 narrow (x @% "pkt")) (x @% "a") ,,
     (maskV F (usesRs2 narrow (x @% "pkt")) (x @% "b") ,,
     (maskV F (usesRs3 narrow (x @% "pkt")) (x @% "c") ,, (x @% "x" ,, tt)))))).

  (* Two inputs that agree on everything the operation reads. *)
  Definition readEq (x y : type InK) : Prop := maskInp x = maskInp y.

  (* They have the same result. *)
  Lemma resOf_readEq : forall x y, readEq x y -> resOf x = resOf y.
  Proof.
    intros x y H; unfold resOf, fuSpec; cbn [Fst Snd].
    rewrite (execResOf_mask F xlen wlen narrow true (x @% "pkt")), (execResOf_mask F xlen wlen narrow true (y @% "pkt")).
    exact (f_equal (fun m : type InK =>
             execResOf true F xlen wlen narrow (m @% "pkt") (m @% "rm") (m @% "a") (m @% "b") (m @% "c") (m @% "x")) H).
  Qed.

  Lemma pkt_readEq : forall x y, readEq x y -> x @% "pkt" = y @% "pkt".
  Proof. intros x y H; exact (f_equal (fun m : type InK => m @% "pkt") H). Qed.

  (* The recorded operands that the operation reads are those the spec reads. *)
  Definition entryOk (s : St) (e : Entry) : Prop :=
    match e with
    | EExec x _ _ | EInt x _ => readEq x (inpOf F xlen narrow s (x @% "pkt") (x @% "x"))
    | _ => True
    end.

  Fixpoint Cons (s : St) (g : list Entry) : Prop :=
    match g with
    | nil => True
    | e :: rest => entryOk s e /\ Cons (entrySem e s) rest
    end.

  (* Pending writers, readers. *)
  Definition pendWE (e : Entry) (r : bits FprIdxSz) : bool :=
    match e with EExec x _ false => wfX x && Zmod.eqb (rdOf x) r | _ => false end.
  Definition pendWL (e : Entry) (r : bits FprIdxSz) : bool :=
    match e with ELoad rd None => Zmod.eqb rd r | _ => false end.
  Definition pendW (e : Entry) (r : bits FprIdxSz) : bool := pendWE e r || pendWL e r.

  Definition writesR (e : Entry) (r : bits FprIdxSz) : bool :=
    match e with
    | EExec x _ _ => wfX x && Zmod.eqb (rdOf x) r
    | ELoad rd _ | EWrite rd _ => Zmod.eqb rd r
    | _ => false
    end.
  Definition readsR (e : Entry) (r : bits FprIdxSz) : bool :=
    match e with
    | EExec x _ _ | EInt x _ =>
        (usesRs1 narrow (x @% "pkt") && Zmod.eqb (pktRs1 (x @% "pkt")) r) ||
        (usesRs2 narrow (x @% "pkt") && Zmod.eqb (pktRs2 (x @% "pkt")) r) ||
        (usesRs3 narrow (x @% "pkt") && Zmod.eqb (pktRs3 (x @% "pkt")) r)
    | _ => false
    end.

  Definition cleanFor (r : bits FprIdxSz) (l : list Entry) : Prop :=
    forall e, In e l -> writesR e r = false /\ readsR e r = false.

  (* No later touch: a pending writer of `r` is followed by no write or read of `r`. *)
  Fixpoint NLT (g : list Entry) : Prop :=
    match g with
    | nil => True
    | e :: rest => (forall r, pendW e r = true -> cleanFor r rest) /\ NLT rest
    end.

  (* The integer results not collected yet, oldest first. *)
  Definition intEntS (x : type InK) : type (IntEntK xlen) := (rdOf x ,, ((resOf x) @% "xres" ,, tt)).

  Definition intEnts (e : Entry) : list (type (IntEntK xlen)) :=
    match e with
    | EInt x IColl => []
    | EInt x _ => [intEntS x]
    | _ => []
    end.

  Definition iqOf (g : list Entry) : list (type (IntEntK xlen)) := flat_map intEnts g.

  Lemma iqOf_app : forall g1 g2, iqOf (g1 ++ g2) = iqOf g1 ++ iqOf g2.
  Proof. intros; apply flat_map_app. Qed.

  Definition flagsE (e : Entry) : bits 5 :=
    match e with
    | EExec x _ false => (resOf x) @% "flags"
    | EInt x IStaged => (resOf x) @% "flags"
    | _ => Zmod.zero
    end.

  (* The uncollected integer-result operations, in issue order: `true` marks a latched one. *)
  Definition uncE (e : Entry) : list (bool * type InK) :=
    match e with
    | EInt x IStaged => [(true, x)]
    | EInt x IQueued => [(false, x)]
    | _ => []
    end.

  Definition unc (g : list Entry) : list (bool * type InK) := flat_map uncE g.

  Lemma unc_app : forall g1 g2, unc (g1 ++ g2) = unc g1 ++ unc g2.
  Proof. intros; apply flat_map_app. Qed.

  Lemma unc_mid : forall pre e post, unc (pre ++ e :: post) = unc pre ++ uncE e ++ unc post.
  Proof. intros; rewrite unc_app; reflexivity. Qed.

  Lemma iqOf_unc : forall g, iqOf g = map (fun bx => intEntS (snd bx)) (unc g).
  Proof.
    induction g as [| e g IH]; [reflexivity |].
    unfold iqOf, unc; cbn [flat_map]; fold (iqOf g) (unc g); rewrite map_app, IH.
    destruct e as [| | | | | | | x [| |]]; reflexivity.
  Qed.

  (* The first latched operation. *)
  Lemma unc_split_staged : forall g qs x ss,
    unc g = map (pair false) qs ++ (true, x) :: map (pair true) ss ->
    exists pre post, g = pre ++ EInt x IStaged :: post /\ unc pre = map (pair false) qs /\ unc post = map (pair true) ss.
  Proof.
    induction g as [| e g IH]; intros qs x ss H; [destruct qs; discriminate H |].
    unfold unc in H; cbn [flat_map] in H; fold (unc g) in H.
    assert (Hskip : uncE e = [] -> exists pre post, e :: g = pre ++ EInt x IStaged :: post /\
                      unc pre = map (pair false) qs /\ unc post = map (pair true) ss).
    { intros He; rewrite He in H; destruct (IH _ _ _ H) as [pre [post [-> [Hpre Hpost]]]].
      exists (e :: pre), post; split; [reflexivity | split; [| exact Hpost]].
      unfold unc; cbn [flat_map]; fold (unc pre); rewrite He; exact Hpre. }
    destruct e as [| | | | | | | y [| |]]; try (apply Hskip; reflexivity); cbn [uncE app] in H.
    - destruct qs as [| q qs]; cbn [map app] in H; [| discriminate H].
      injection H as <- Hg; exists [], g; split; [reflexivity | split; [reflexivity | exact Hg]].
    - destruct qs as [| q qs]; cbn [map app] in H; [discriminate H |].
      injection H as <- Hg; destruct (IH _ _ _ Hg) as [pre [post [-> [Hpre Hpost]]]].
      exists (EInt y IQueued :: pre), post; split; [reflexivity | split; [| exact Hpost]].
      unfold unc; cbn [flat_map uncE app map]; fold (unc pre); rewrite Hpre; reflexivity.
  Qed.

  (* The oldest queued result. *)
  Lemma unc_split_queued : forall g x rest, unc g = (false, x) :: rest ->
    exists pre post, g = pre ++ EInt x IQueued :: post /\ unc pre = [] /\ unc post = rest.
  Proof.
    induction g as [| e g IH]; intros x rest H; [discriminate H |].
    unfold unc in H; cbn [flat_map] in H; fold (unc g) in H.
    assert (Hskip : uncE e = [] -> exists pre post, e :: g = pre ++ EInt x IQueued :: post /\ unc pre = [] /\ unc post = rest).
    { intros He; rewrite He in H; destruct (IH _ _ H) as [pre [post [-> [Hpre Hpost]]]].
      exists (e :: pre), post; split; [reflexivity | split; [| exact Hpost]].
      unfold unc; cbn [flat_map]; fold (unc pre); rewrite He; exact Hpre. }
    destruct e as [| | | | | | | y [| |]]; try (apply Hskip; reflexivity); cbn [uncE app] in H.
    - discriminate H.
    - injection H as <- Hg; exists [], g; split; [reflexivity | split; [reflexivity | exact Hg]].
  Qed.

  (* No latched operation. *)
  Lemma unc_nostaged : forall g qs, unc g = map (pair false) qs -> forall x, ~ In (EInt x IStaged) g.
  Proof.
    intros g qs H x Hin; destruct (in_split _ _ Hin) as [pre [post ->]].
    rewrite unc_mid in H; cbn [uncE app] in H.
    assert (Hi : In (true, x) (map (pair false) qs)) by (rewrite <- H; apply in_or_app; right; left; reflexivity).
    apply in_map_iff in Hi; destruct Hi as [y [Hy _]]; discriminate Hy.
  Qed.

  Definition pendFlags (g : list Entry) : bits 5 := fold_right (fun e acc => Zmod.or (flagsE e) acc) Zmod.zero g.

  Definition entryPendIn (i : nat) (e : Entry) : list (type InK) :=
    match e with EExec x j false => if Nat.eqb j i then [x] else [] | _ => [] end.

  Definition pendIn (g : list Entry) (i : nat) : list (type InK) := flat_map (entryPendIn i) g.

  (* ===========================================================================
   * 2. GENERIC GHOST-LIST LEMMAS
   * =========================================================================== *)

  Lemma foldSem_app : forall g1 g2 s, foldSem (g1 ++ g2) s = foldSem g2 (foldSem g1 s).
  Proof. intros; unfold foldSem; apply fold_left_app. Qed.

  Lemma foldSem_snoc : forall g e s, foldSem (g ++ [e]) s = entrySem e (foldSem g s).
  Proof. intros; rewrite foldSem_app; reflexivity. Qed.

  Lemma Cons_app : forall g1 g2 s, Cons s (g1 ++ g2) <-> Cons s g1 /\ Cons (foldSem g1 s) g2.
  Proof.
    induction g1 as [| e g1 IH]; intros g2 s; cbn [app Cons]; [tauto |].
    rewrite IH; unfold foldSem; cbn [fold_left]; tauto.
  Qed.

  Lemma Cons_snoc : forall g e s, Cons s (g ++ [e]) <-> Cons s g /\ entryOk (foldSem g s) e.
  Proof. intros; rewrite Cons_app; cbn [Cons]; tauto. Qed.

  Lemma existsb_app3 : forall (f : Entry -> bool) pre e post,
    existsb f (pre ++ e :: post) = existsb f pre || f e || existsb f post.
  Proof. intros; rewrite existsb_app; cbn [existsb]; apply orb_assoc. Qed.

  Lemma pendFlags_app : forall g1 g2, pendFlags (g1 ++ g2) = Zmod.or (pendFlags g1) (pendFlags g2).
  Proof.
    induction g1 as [| e g1 IH]; intros g2; cbn [app pendFlags fold_right].
    - rewrite bits_or_0_l; reflexivity.
    - fold (pendFlags (g1 ++ g2)) (pendFlags g1); rewrite IH, bits_or_assoc; reflexivity.
  Qed.

  Lemma pendIn_app : forall g1 g2 i, pendIn (g1 ++ g2) i = pendIn g1 i ++ pendIn g2 i.
  Proof. intros; unfold pendIn; apply flat_map_app. Qed.

  Lemma NLT_app : forall g1 g2,
    NLT (g1 ++ g2) <-> NLT g1 /\ NLT g2 /\ (forall e r, In e g1 -> pendW e r = true -> cleanFor r g2).
  Proof.
    induction g1 as [| e g1 IH]; intros g2; cbn [app NLT].
    - split; [intros H; split; [exact I | split; [exact H | intros ? ? []]] | tauto].
    - rewrite IH; split.
      + intros [He [H1 [H2 H3]]]; split; [split; [| exact H1] | split; [exact H2 |]].
        * intros r Hr e' He'; apply (He r Hr); apply in_or_app; left; exact He'.
        * intros e0 r [<- | Hin] Hr e' He'; [apply (He r Hr); apply in_or_app; right; exact He' | exact (H3 e0 r Hin Hr e' He')].
      + intros [[He H1] [H2 H3]]; split; [| split; [exact H1 | split; [exact H2 |]]].
        * intros r Hr e' He'; apply in_app_or in He'; destruct He' as [He' | He'];
            [exact (He r Hr e' He') | exact (H3 e r (or_introl eq_refl) Hr e' He')].
        * intros e0 r Hin Hr; exact (H3 e0 r (or_intror Hin) Hr).
  Qed.

  Lemma length_filter_app : forall (f : Entry -> bool) g1 g2,
    length (filter f (g1 ++ g2)) = (length (filter f g1) + length (filter f g2))%nat.
  Proof. intros; rewrite filter_app, length_app; reflexivity. Qed.

  (* --- How each entry changes the views --- *)

  Lemma archFrm_entrySem : forall e s,
    archFrm flen (entrySem e s) =
    match e with EFrm v => v | EFcsr v => evalExpr (TruncMsb 3 5 (Var type (Bit 8) v)) | _ => archFrm flen s end.
  Proof.
    intros [x i d | rd [v |] | rd v | v | v | v | v | x c] s; cbn [entrySem]; try reflexivity;
      unfold applyRes; destruct ((resOf x) @% "writesF"); reflexivity.
  Qed.

  Lemma archFs_entrySem : forall e s,
    archFs flen (entrySem e s) = match e with EFs v => v | _ => dirtyZ end.
  Proof.
    intros [x i d | rd [v |] | rd v | v | v | v | v | x c] s; cbn [entrySem]; try reflexivity;
      unfold applyRes; destruct ((resOf x) @% "writesF"); reflexivity.
  Qed.

  Lemma archFflags_entrySem : forall e s,
    archFflags flen (entrySem e s) =
    match e with
    | EExec x _ _ | EInt x _ => Zmod.or (archFflags flen s) ((resOf x) @% "flags")
    | EFflags v => v
    | EFcsr v => evalExpr (TruncLsb 3 5 (Var type (Bit 8) v))
    | _ => archFflags flen s
    end.
  Proof.
    intros [x i d | rd [v |] | rd v | v | v | v | v | x c] s; cbn [entrySem]; try reflexivity;
      unfold applyRes; destruct ((resOf x) @% "writesF"); reflexivity.
  Qed.

  Lemma archFpr_entrySem_other : forall e s r, writesR e r = false -> archFpr flen (entrySem e s) r = archFpr flen s r.
  Proof.
    intros [x i d | rd [v |] | rd v | v | v | v | v | x c] s r Hw; cbn [entrySem writesR] in *;
      unfold writeSem, frmWriteSem, fflagsWriteSem, fcsrWriteSem, fsWriteSem;
      rewrite ?archFpr_setFs, ?archFpr_setFflags, ?archFpr_setFrm;
      try (apply archFpr_setFpr_other; intros He; subst r; rewrite Zmod.eqb_refl in Hw; discriminate Hw);
      try (match goal with |- ?a = ?a => reflexivity end).
    unfold applyRes, wfX in *; set (rx := resOf x) in *; clearbody rx.
    rewrite archFpr_setFs, archFpr_setFflags; destruct (rx @% "writesF"); [| reflexivity].
    cbn [andb] in Hw; apply archFpr_setFpr_other; intros He; subst r; rewrite Zmod.eqb_refl in Hw; discriminate.
  Qed.

  Lemma archFpr_foldSem_other : forall g s r, (forall e, In e g -> writesR e r = false) ->
    archFpr flen (foldSem g s) r = archFpr flen s r.
  Proof.
    induction g as [| e g IH]; intros s r Hw; [reflexivity |].
    unfold foldSem; cbn [fold_left]; fold (foldSem g (entrySem e s)).
    rewrite IH by (intros e' He'; apply Hw; right; exact He').
    apply archFpr_entrySem_other, Hw; left; reflexivity.
  Qed.

  (* Two states agreeing everywhere except on register `rd`. *)
  Definition agreeExcept (rd : bits FprIdxSz) (s1 s2 : St) : Prop :=
    archFrm flen s1 = archFrm flen s2 /\ archFflags flen s1 = archFflags flen s2 /\ archFs flen s1 = archFs flen s2 /\
    forall r, r <> rd -> archFpr flen s1 r = archFpr flen s2 r.

  Lemma archFpr_setFpr : forall (s : St) i j v,
    archFpr flen (archSetFpr flen s i v) j = if Zmod.eqb j i then v else archFpr flen s j.
  Proof.
    intros s i j v; destruct (Zmod.eqb_spec j i) as [-> | Hne];
      [apply archFpr_setFpr_same | apply archFpr_setFpr_other; exact Hne].
  Qed.

  Lemma agreeExcept_setFpr : forall rd s1 s2 i v, agreeExcept rd s1 s2 ->
    agreeExcept rd (archSetFpr flen s1 i v) (archSetFpr flen s2 i v).
  Proof.
    intros rd s1 s2 i v [H1 [H2 [H3 H4]]]; split; [exact H1 | split; [exact H2 | split; [exact H3 |]]].
    intros r Hr; rewrite !archFpr_setFpr; destruct (Zmod.eqb r i); [reflexivity | apply H4; exact Hr].
  Qed.

  Lemma agreeExcept_entrySem : forall rd e s1 s2, agreeExcept rd s1 s2 -> agreeExcept rd (entrySem e s1) (entrySem e s2).
  Proof.
    intros rd e s1 s2 Ha.
    assert (Hfpr : forall r, r <> rd -> archFpr flen (entrySem e s1) r = archFpr flen (entrySem e s2) r).
    { destruct Ha as [_ [_ [_ H4]]].
      destruct e as [x i d | rd' [v |] | rd' v | v | v | v | v | x c]; cbn [entrySem]; intros r Hr;
        unfold writeSem, frmWriteSem, fflagsWriteSem, fcsrWriteSem, fsWriteSem;
        rewrite ?archFpr_setFs, ?archFpr_setFflags, ?archFpr_setFrm, ?archFpr_setFpr;
        try (apply H4; exact Hr).
      1: unfold applyRes; set (rx := resOf x); clearbody rx; rewrite !archFpr_setFs, !archFpr_setFflags;
         destruct (rx @% "writesF"); [rewrite !archFpr_setFpr | apply H4; exact Hr].
      all: destruct (Zmod.eqb r _); [reflexivity | apply H4; exact Hr]. }
    destruct Ha as [H1 [H2 [H3 _]]].
    split; [rewrite !archFrm_entrySem, H1; reflexivity |].
    split; [rewrite !archFflags_entrySem, H2; reflexivity |].
    split; [rewrite !archFs_entrySem; reflexivity | exact Hfpr].
  Qed.

  Lemma agreeExcept_foldSem : forall rd g s1 s2, agreeExcept rd s1 s2 -> agreeExcept rd (foldSem g s1) (foldSem g s2).
  Proof.
    intros rd; induction g as [| e g IH]; intros s1 s2 Ha; [exact Ha |].
    unfold foldSem; cbn [fold_left]; apply IH, agreeExcept_entrySem, Ha.
  Qed.

  Lemma maskInp_inpOf : forall (s : St) pkt (x : bits xlen),
    maskInp (inpOf F xlen narrow s pkt x) =
    (pkt ,, (rmOf pkt (archFrm flen s) ,,
     (maskV F (usesRs1 narrow pkt) (archFpr flen s (pktRs1 pkt)) ,,
     (maskV F (usesRs2 narrow pkt) (archFpr flen s (pktRs2 pkt)) ,,
     (maskV F (usesRs3 narrow pkt) (archFpr flen s (pktRs3 pkt)) ,, (x ,, tt)))))).
  Proof. reflexivity. Qed.

  Lemma inpOf_agree : forall rd s1 s2 pkt x, agreeExcept rd s1 s2 ->
    (usesRs1 narrow pkt = true -> pktRs1 pkt <> rd) -> (usesRs2 narrow pkt = true -> pktRs2 pkt <> rd) ->
    (usesRs3 narrow pkt = true -> pktRs3 pkt <> rd) ->
    readEq (inpOf F xlen narrow s1 pkt x) (inpOf F xlen narrow s2 pkt x).
  Proof.
    intros rd s1 s2 pkt x [H1 [_ [_ H4]]] Hr1 Hr2 Hr3; unfold readEq; rewrite !maskInp_inpOf, H1.
    destruct (usesRs1 narrow pkt); [rewrite (H4 _ (Hr1 eq_refl)) |];
      (destruct (usesRs2 narrow pkt); [rewrite (H4 _ (Hr2 eq_refl)) |]);
      (destruct (usesRs3 narrow pkt); [rewrite (H4 _ (Hr3 eq_refl)) |]); reflexivity.
  Qed.

  (* A source that is read and is not `r`. *)
  Lemma readsR_false : forall (pkt : type (FpuPktK narrow)) r,
    (usesRs1 narrow pkt && Zmod.eqb (pktRs1 pkt) r) || (usesRs2 narrow pkt && Zmod.eqb (pktRs2 pkt) r) ||
    (usesRs3 narrow pkt && Zmod.eqb (pktRs3 pkt) r) = false ->
    (usesRs1 narrow pkt = true -> pktRs1 pkt <> r) /\ (usesRs2 narrow pkt = true -> pktRs2 pkt <> r) /\
    (usesRs3 narrow pkt = true -> pktRs3 pkt <> r).
  Proof.
    intros pkt r H; apply orb_false_iff in H; destruct H as [H H3]; apply orb_false_iff in H; destruct H as [H1 H2].
    repeat split; intros Hu Heq; [rewrite Hu, Heq, Zmod.eqb_refl in H1 | rewrite Hu, Heq, Zmod.eqb_refl in H2 |
                                  rewrite Hu, Heq, Zmod.eqb_refl in H3]; discriminate.
  Qed.

  Lemma readsR_intro : forall (pkt : type (FpuPktK narrow)) r,
    (usesRs1 narrow pkt = true -> pktRs1 pkt <> r) -> (usesRs2 narrow pkt = true -> pktRs2 pkt <> r) ->
    (usesRs3 narrow pkt = true -> pktRs3 pkt <> r) ->
    (usesRs1 narrow pkt && Zmod.eqb (pktRs1 pkt) r) || (usesRs2 narrow pkt && Zmod.eqb (pktRs2 pkt) r) ||
    (usesRs3 narrow pkt && Zmod.eqb (pktRs3 pkt) r) = false.
  Proof.
    intros pkt r H1 H2 H3.
    assert (G : forall (u : bool) (rs : bits FprIdxSz), (u = true -> rs <> r) -> u && Zmod.eqb rs r = false).
    { intros u rs Hu; destruct u; [| reflexivity]; cbn [andb].
      destruct (Zmod.eqb_spec rs r) as [E | _]; [exfalso; exact (Hu eq_refl E) | reflexivity]. }
    rewrite (G _ _ H1), (G _ _ H2), (G _ _ H3); reflexivity.
  Qed.

  Lemma Cons_agree : forall rd g s1 s2, agreeExcept rd s1 s2 ->
    (forall e, In e g -> readsR e rd = false) -> Cons s1 g -> Cons s2 g.
  Proof.
    intros rd; induction g as [| e g IH]; intros s1 s2 Ha Hr Hc; [exact I |].
    destruct Hc as [He Hc]; split.
    - destruct e as [x i d | | | | | | | x d]; try exact I; cbn [entryOk] in *.
      all: specialize (Hr _ (or_introl eq_refl)); cbn [readsR] in Hr.
      all: destruct (readsR_false _ _ Hr) as [Hr1 [Hr2 Hr3]].
      all: exact (eq_trans He (inpOf_agree rd _ _ _ _ Ha Hr1 Hr2 Hr3)).
    - apply (IH (entrySem e s1)); [apply agreeExcept_entrySem, Ha | intros e' He'; apply Hr; right; exact He' | exact Hc].
  Qed.

  (* ===========================================================================
   * 3. THE RELATION
   * =========================================================================== *)

  Variable lps : list (FUP F xlen narrow).
  Local Abbreviation ls := (map (fuL F xlen narrow) lps).
  Local Abbreviation LsSt := (TreeState ElemState (fusTree F xlen narrow ls)).

  (* FUs accept only operations whose result goes to an f register (true of the standard
   * fus). *)
  Definition FUsWf : Prop :=
    forall p, In p lps -> forall x : type InK, acceptsF F xlen narrow (fuL F xlen narrow p) (x @% "pkt") = true ->
      wfX x = true /\ wfOf (x @% "pkt") = true.

  (* An integer-result operation: its result goes to an integer register. *)
  Definition IntOp (x : type InK) : Prop := opWritesXV narrow (x @% "pkt" @% "op") = true.

  Local Abbreviation stOfX := (stOf F xlen narrow).

  (* The integer-result block holds the uncollected operations: the queue the results of the
   * computed ones, then the latch the one not computed yet. *)
  Definition IntRel (ib : IntqSt ISK xlen nint) (g : list Entry) : Prop :=
    exists qs ss, unc g = map (pair false) qs ++ map (pair true) ss /\ Forall IntOp ss /\
      IntqHolds ISK xlen nint ib (map intEntS qs) (map stOfX ss).

  Lemma IntRel_snoc : forall ib g e, uncE e = [] -> IntRel ib g -> IntRel ib (g ++ [e]).
  Proof.
    intros ib g e He [qs [ss [Hu H]]]; exists qs, ss; split; [| exact H].
    rewrite unc_app; unfold unc at 2; cbn [flat_map]; rewrite He, !app_nil_r; exact Hu.
  Qed.

  Lemma IntRel_swap : forall ib pre e e' post, uncE e = uncE e' ->
    IntRel ib (pre ++ e :: post) -> IntRel ib (pre ++ e' :: post).
  Proof.
    intros ib pre e e' post He [qs [ss [Hu H]]]; exists qs, ss; split; [| exact H].
    rewrite unc_mid, <- He, <- unc_mid; exact Hu.
  Qed.

  (* Latching a new operation, computing the latched one, collecting the oldest result. *)
  Lemma IntRel_stage : forall ib' g qs ss x,
    unc g = map (pair false) qs ++ map (pair true) ss -> Forall IntOp ss -> IntOp x ->
    IntqHolds ISK xlen nint ib' (map intEntS qs) (map stOfX ss ++ [stOfX x]) ->
    IntRel ib' (g ++ [EInt x IStaged]).
  Proof.
    intros ib' g qs ss x Hu Hop Hx Hb; exists qs, (ss ++ [x]); split; [| split].
    - rewrite unc_app, Hu, map_app, app_assoc; reflexivity.
    - apply Forall_app; split; [exact Hop | constructor; [exact Hx | constructor]].
    - rewrite map_app; exact Hb.
  Qed.

  Lemma IntRel_comp : forall ib' pre post qs ss x,
    unc pre = map (pair false) qs -> unc post = map (pair true) ss -> Forall IntOp ss ->
    IntqHolds ISK xlen nint ib' (map intEntS qs ++ [intEntS x]) (map stOfX ss) ->
    IntRel ib' (pre ++ EInt x IQueued :: post).
  Proof.
    intros ib' pre post qs ss x Hpre Hpost Hop Hb; exists (qs ++ [x]), ss; split; [| split; [exact Hop |]].
    - rewrite unc_mid, Hpre, Hpost, map_app, <- app_assoc; reflexivity.
    - rewrite map_app; exact Hb.
  Qed.

  Lemma IntRel_coll : forall ib' pre post qs ss x,
    unc pre = [] -> unc post = map (pair false) qs ++ map (pair true) ss -> Forall IntOp ss ->
    IntqHolds ISK xlen nint ib' (map intEntS qs) (map stOfX ss) ->
    IntRel ib' (pre ++ EInt x IColl :: post).
  Proof.
    intros ib' pre post qs ss x Hpre Hpost Hop Hb; exists qs, ss; split; [| split; [exact Hop | exact Hb]].
    rewrite unc_mid, Hpre; exact Hpost.
  Qed.

  Record RelC (g : list Entry) (A : St) (p lp : bits RegVecSz) (ib : IntqSt ISK xlen nint) (Ls : LsSt) (sigma : St) : Prop := {
    r_cons  : Cons sigma g ;
    r_fpr   : forall r, bitOf p r = false -> archFpr flen A r = archFpr flen (foldSem g sigma) r ;
    r_frm   : archFrm flen A = archFrm flen (foldSem g sigma) ;
    r_fs    : archFs flen A = archFs flen (foldSem g sigma) ;
    r_ff    : archFflags flen (foldSem g sigma) = Zmod.or (archFflags flen A) (pendFlags g) ;
    r_pend  : forall r, bitOf p r = existsb (fun e => pendWE e r) g ;
    r_lpend : forall r, bitOf lp r = existsb (fun e => pendWL e r) g ;
    r_iq    : IntRel ib g ;
    r_fus : FUsHold F xlen narrow lps Ls (pendIn g) ;
    r_nlt   : NLT g ;
    r_route : forall x i d, In (EExec x i d) g -> route F xlen narrow lps (x @% "pkt") = Some i
  }.

  (* --- Consequences --- *)

  Lemma busy_p : forall (p lp : bits RegVecSz) r, busyF p lp r = false -> bitOf p r = false.
  Proof. intros p lp r H; unfold busyF in H; apply orb_false_iff in H; exact (proj1 H). Qed.

  Lemma existsb_orb : forall (f h : Entry -> bool) l, existsb (fun e => f e || h e) l = existsb f l || existsb h l.
  Proof.
    induction l as [| e l IH]; [reflexivity |]; cbn [existsb]; rewrite IH.
    destruct (f e), (h e), (existsb f l), (existsb h l); reflexivity.
  Qed.

  Lemma busy_existsb : forall g A p lp ib Ls sigma r, RelC g A p lp ib Ls sigma ->
    busyF p lp r = existsb (fun e => pendW e r) g.
  Proof. intros g A p lp ib Ls sigma r H; unfold busyF, pendW; rewrite existsb_orb, (r_pend _ _ _ _ _ _ _ H), (r_lpend _ _ _ _ _ _ _ H); reflexivity. Qed.

  Lemma notbusy_nopend : forall g A p lp ib Ls sigma r, RelC g A p lp ib Ls sigma ->
    busyF p lp r = false -> forall e, In e g -> pendW e r = false.
  Proof.
    intros g A p lp ib Ls sigma r H Hb e He; rewrite (busy_existsb _ _ _ _ _ _ _ r H) in Hb.
    destruct (pendW e r) eqn:Hp; [| reflexivity].
    exfalso; assert (existsb (fun e => pendW e r) g = true) by (apply existsb_exists; exists e; split; assumption).
    congruence.
  Qed.

  Lemma pendWE_writes : forall e r, pendWE e r = true -> writesR e r = true.
  Proof. intros [x i [|] | | | | | | |] r H; cbn [pendWE writesR] in *; try discriminate; exact H. Qed.
  Lemma pendWL_writes : forall e r, pendWL e r = true -> writesR e r = true.
  Proof. intros [| rd [v |] | | | | | |] r H; cbn [pendWL writesR] in *; try discriminate; exact H. Qed.
  Lemma pendW_writes : forall e r, pendW e r = true -> writesR e r = true.
  Proof. intros e r H; unfold pendW in H; apply orb_true_iff in H; destruct H; [apply pendWE_writes | apply pendWL_writes]; assumption. Qed.

  Lemma route_accepts : forall l pkt i, route F xlen narrow l pkt = Some i ->
    exists p, nth_error l i = Some p /\ acceptsF F xlen narrow (fuL F xlen narrow p) pkt = true.
  Proof.
    induction l as [| q l IH]; intros pkt i H; cbn [route] in H; [discriminate |].
    destruct (acceptsF F xlen narrow (fuL F xlen narrow q) pkt) eqn:Ha.
    - injection H as <-; exists q; split; [reflexivity | exact Ha].
    - destruct (route F xlen narrow l pkt) as [j |] eqn:Hr; [| discriminate].
      injection H as <-; destruct (IH _ _ Hr) as [q' [Hq Haq]]; exists q'; split; [exact Hq | exact Haq].
  Qed.

  Lemma route_wf : FUsWf -> forall (x : type InK) i, route F xlen narrow lps (x @% "pkt") = Some i ->
    wfX x = true /\ wfOf (x @% "pkt") = true.
  Proof.
    intros Hwf x i Hr; destruct (route_accepts _ _ _ Hr) as [q [Hq Ha]].
    apply (Hwf q); [eapply nth_error_In; exact Hq | exact Ha].
  Qed.

  Lemma sbOkF_true : forall p lp (pkt : type (FpuPktK narrow)) wf, sbOkF p lp pkt wf = true ->
    (usesRs1 narrow pkt = true -> busyF p lp (pktRs1 pkt) = false) /\
    (usesRs2 narrow pkt = true -> busyF p lp (pktRs2 pkt) = false) /\
    (usesRs3 narrow pkt = true -> busyF p lp (pktRs3 pkt) = false) /\
    (wf = true -> busyF p lp (pktRd pkt) = false).
  Proof.
    intros p lp pkt wf H; unfold sbOkF in H.
    repeat (apply andb_true_iff in H; destruct H as [H ?]).
    repeat split; intros Hu; rewrite Hu in *; apply negb_true_iff; assumption.
  Qed.

  Lemma bitOf_setV : forall w r j, bitOf (bitSetV w r) j = if Zmod.eqb j r then true else bitOf w j.
  Proof. intros; apply bitOf_set. Qed.
  Lemma bitOf_clrV : forall w r j, bitOf (bitClrV w r) j = if Zmod.eqb j r then false else bitOf w j.
  Proof. intros; apply bitOf_clr. Qed.

  Lemma inpOf_pkt : forall (A : St) pkt (xv : bits xlen), (inpOf F xlen narrow A pkt xv) @% "pkt" = pkt.
  Proof. reflexivity. Qed.

  (* ===========================================================================
   * 4. PRESERVATION: ISSUE
   * =========================================================================== *)

  (* The operands read at issue are the spec's, for the sources that are read: those are not busy. *)
  Lemma inpOf_rel : forall g A p lp ib Ls sigma pkt (xv : bits xlen), RelC g A p lp ib Ls sigma ->
    (usesRs1 narrow pkt = true -> busyF p lp (pktRs1 pkt) = false) ->
    (usesRs2 narrow pkt = true -> busyF p lp (pktRs2 pkt) = false) ->
    (usesRs3 narrow pkt = true -> busyF p lp (pktRs3 pkt) = false) ->
    readEq (inpOf F xlen narrow A pkt xv) (inpOf F xlen narrow (foldSem g sigma) pkt xv).
  Proof.
    intros g A p lp ib Ls sigma pkt xv H Hb1 Hb2 Hb3; unfold readEq; rewrite !maskInp_inpOf, (r_frm _ _ _ _ _ _ _ H).
    destruct (usesRs1 narrow pkt); [rewrite (r_fpr _ _ _ _ _ _ _ H _ (busy_p _ _ _ (Hb1 eq_refl))) |];
      (destruct (usesRs2 narrow pkt); [rewrite (r_fpr _ _ _ _ _ _ _ H _ (busy_p _ _ _ (Hb2 eq_refl))) |]);
      (destruct (usesRs3 narrow pkt); [rewrite (r_fpr _ _ _ _ _ _ _ H _ (busy_p _ _ _ (Hb3 eq_refl))) |]); reflexivity.
  Qed.

  Lemma relC_issue : forall g A p lp ib Ls sigma pkt (xv : bits xlen) i Ls',
    FUsWf -> RelC g A p lp ib Ls sigma ->
    sbOkF p lp pkt true = true -> route F xlen narrow lps pkt = Some i ->
    FUsHold F xlen narrow lps Ls' (setAt F xlen narrow (pendIn g) i (pendIn g i ++ [inpOf F xlen narrow A pkt xv])) ->
    RelC (g ++ [EExec (inpOf F xlen narrow A pkt xv) i false]) (archSetFs flen A dirtyZ)
      (bitSetV p (pktRd pkt)) lp ib Ls' sigma.
  Proof.
    intros g A p lp ib Ls sigma pkt xv i Ls' Hwfl H Hsb Hr Hl'.
    set (x := inpOf F xlen narrow A pkt xv) in *.
    set (tau := foldSem g sigma).
    destruct (sbOkF_true _ _ _ _ Hsb) as [Hb1 [Hb2 [Hb3 Hrd]]]; specialize (Hrd eq_refl).
    assert (Hwf : wfX x = true) by (apply (route_wf Hwfl x i); exact Hr).
    assert (Hx : readEq x (inpOf F xlen narrow tau pkt xv)) by (exact (inpOf_rel _ _ _ _ _ _ _ pkt xv H Hb1 Hb2 Hb3)).
    (* pending writers of the sources / destination *)
    assert (Hnp : forall r, busyF p lp r = false -> forall e0, In e0 g -> pendW e0 r = false)
      by (intros r Hb; exact (notbusy_nopend _ _ _ _ _ _ _ r H Hb)).
    constructor.
    - apply Cons_snoc; split; [exact (r_cons _ _ _ _ _ _ _ H) | exact Hx].
    - intros r Hb; rewrite foldSem_snoc; fold tau.
      change (archFpr flen (archSetFs flen A dirtyZ) r) with (archFpr flen A r).
      rewrite bitOf_setV in Hb.
      rewrite archFpr_entrySem_other.
      + apply (r_fpr _ _ _ _ _ _ _ H).
        destruct (Zmod.eqb r (pktRd pkt)); [discriminate | exact Hb].
      + cbn [writesR]; rewrite Hwf; cbn [andb].
        destruct (Zmod.eqb_spec (rdOf x) r) as [<- | _]; [| reflexivity].
        change (rdOf x) with (pktRd pkt) in Hb; rewrite Zmod.eqb_refl in Hb; discriminate.
    - rewrite foldSem_snoc, archFrm_entrySem; exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite foldSem_snoc, archFs_entrySem; reflexivity.
    - rewrite foldSem_snoc, archFflags_entrySem, (r_ff _ _ _ _ _ _ _ H), pendFlags_app.
      cbn [pendFlags fold_right flagsE]; rewrite bits_or_0_r, bits_or_assoc; reflexivity.
    - intros r; rewrite existsb_app; cbn [existsb pendWE]; rewrite orb_false_r, Hwf; cbn [andb].
      rewrite bitOf_setV, (r_pend _ _ _ _ _ _ _ H); change (rdOf x) with (pktRd pkt).
      destruct (Zmod.eqb_spec r (pktRd pkt)) as [-> | Hne]; [rewrite Zmod.eqb_refl, orb_true_r; reflexivity |].
      replace (Zmod.eqb (pktRd pkt) r) with false; [rewrite orb_false_r; reflexivity |].
      symmetry; apply Zmod_eqb_neq; intros He; apply Hne; symmetry; exact He.
    - intros r; rewrite existsb_app; cbn [existsb pendWL]; rewrite orb_false_r; exact (r_lpend _ _ _ _ _ _ _ H r).
    - apply IntRel_snoc; [reflexivity | exact (r_iq _ _ _ _ _ _ _ H)].
    - eapply FUsHold_ext; [| exact Hl']; intros j; unfold setAt; rewrite pendIn_app.
      change (pendIn [EExec x i false] j) with (entryPendIn j (EExec x i false) ++ []); cbn [entryPendIn].
      destruct (Nat.eqb_spec j i) as [-> | Hne].
      + rewrite Nat.eqb_refl; reflexivity.
      + rewrite (proj2 (Nat.eqb_neq i j) (fun Hij => Hne (eq_sym Hij))); cbn [app]; rewrite app_nil_r; reflexivity.
    - apply NLT_app; split; [exact (r_nlt _ _ _ _ _ _ _ H) | split; [split; [intros r _ ? [] | exact I] |]].
      intros e0 r He0 Hp e' [<- | []]; split.
      + cbn [writesR]; rewrite Hwf; cbn [andb].
        destruct (Zmod.eqb_spec (rdOf x) r) as [Heq | _]; [| reflexivity].
        change (rdOf x) with (pktRd pkt) in Heq; subst r.
        rewrite (Hnp _ Hrd e0 He0) in Hp; discriminate.
      + cbn [readsR]; change (x @% "pkt") with pkt.
        apply readsR_intro; intros Hu E; subst r;
          [rewrite (Hnp _ (Hb1 Hu) e0 He0) in Hp | rewrite (Hnp _ (Hb2 Hu) e0 He0) in Hp |
           rewrite (Hnp _ (Hb3 Hu) e0 He0) in Hp]; discriminate.
    - intros x' i' d Hin; apply in_app_or in Hin; destruct Hin as [Hin | [Heq | []]].
      + exact (r_route _ _ _ _ _ _ _ H _ _ _ Hin).
      + injection Heq as <- <- _; exact Hr.
  Qed.

  (* ===========================================================================
   * 5. PRESERVATION: COMPLETION OF A PENDING OPERATION
   * =========================================================================== *)

  Lemma markDone_split : forall g i x xs, pendIn g i = x :: xs ->
    exists pre post, g = pre ++ EExec x i false :: post /\ pendIn pre i = [] /\ pendIn post i = xs.
  Proof.
    induction g as [| e g IH]; intros i x xs H; [discriminate |].
    unfold pendIn in H; cbn [flat_map] in H; fold (pendIn g i) in H.
    destruct e as [y j [|] | | | | | | |]; cbn [entryPendIn app] in H;
      try (destruct (IH _ _ _ H) as [pre [post [-> [Hpre Hpost]]]];
           eexists (_ :: pre), post; split; [reflexivity | split; [exact Hpre | exact Hpost]]).
    destruct (Nat.eqb_spec j i) as [-> | Hne]; cbn [app] in H.
    - injection H as <- <-; exists [], g; split; [reflexivity | split; reflexivity].
    - destruct (IH _ _ _ H) as [pre [post [-> [Hpre Hpost]]]].
      exists (EExec y j false :: pre), post; split; [reflexivity |]; split; [| exact Hpost].
      unfold pendIn; cbn [flat_map entryPendIn]; rewrite (proj2 (Nat.eqb_neq j i) Hne); exact Hpre.
  Qed.

  Lemma existsb_false_intro : forall (f : Entry -> bool) l, (forall e, In e l -> f e = false) -> existsb f l = false.
  Proof.
    intros f l H; induction l as [| e l IH]; [reflexivity |]; cbn [existsb].
    rewrite (H e (or_introl eq_refl)), IH; [reflexivity | intros e' He'; apply H; right; exact He'].
  Qed.

  Lemma or_swap5 : forall (a f P Q : bits 5),
    Zmod.or a (Zmod.or P (Zmod.or f Q)) = Zmod.or (Zmod.or a f) (Zmod.or P (Zmod.or Zmod.zero Q)).
  Proof.
    intros; rewrite bits_or_0_l, !bits_or_assoc; f_equal.
    rewrite <- !bits_or_assoc; f_equal; apply bits_or_comm.
  Qed.

  Lemma relC_mark : forall g A p lp ib Ls sigma pre post x i,
    RelC g A p lp ib Ls sigma -> g = pre ++ EExec x i false :: post -> pendIn pre i = [] ->
    let g' := pre ++ EExec x i true :: post in
    Cons sigma g' /\ foldSem g' sigma = foldSem g sigma /\
    archFflags flen (foldSem g sigma) = Zmod.or (Zmod.or (archFflags flen A) ((resOf x) @% "flags")) (pendFlags g') /\
    (forall r, existsb (fun e => pendWE e r) g = existsb (fun e => pendWE e r) g' || (wfX x && Zmod.eqb (rdOf x) r)) /\
    (forall r, existsb (fun e => pendWL e r) g' = existsb (fun e => pendWL e r) g) /\
    iqOf g' = iqOf g /\
    (forall j, pendIn g' j = setAt F xlen narrow (pendIn g) i (pendIn post i) j) /\
    NLT g' /\
    (forall x' i' d, In (EExec x' i' d) g' -> route F xlen narrow lps (x' @% "pkt") = Some i').
  Proof.
    intros g A p lp ib Ls sigma pre post x i H -> Hpre g'.
    pose proof (r_cons _ _ _ _ _ _ _ H) as Hc; apply Cons_app in Hc; destruct Hc as [Hc1 [He Hc2]].
    split; [apply Cons_app; split; [exact Hc1 | split; [exact He | exact Hc2]] |].
    split; [unfold g'; rewrite !foldSem_app; reflexivity |].
    split.
    { rewrite (r_ff _ _ _ _ _ _ _ H); unfold g'; rewrite !pendFlags_app; cbn [pendFlags fold_right flagsE].
      apply or_swap5. }
    split.
    { intros r; unfold g'; rewrite !existsb_app3; cbn [pendWE]; rewrite orb_false_r.
      destruct (existsb (fun e => pendWE e r) pre), (wfX x && Zmod.eqb (rdOf x) r), (existsb (fun e => pendWE e r) post); reflexivity. }
    split; [intros r; unfold g'; rewrite !existsb_app3; reflexivity |].
    split.
    { unfold g'; rewrite !iqOf_app; reflexivity. }
    split.
    { intros j; unfold setAt, g'; rewrite !pendIn_app.
      change (pendIn (EExec x i true :: post) j) with (pendIn post j).
      change (pendIn (EExec x i false :: post) j) with (entryPendIn j (EExec x i false) ++ pendIn post j); cbn [entryPendIn].
      destruct (Nat.eqb_spec j i) as [-> | Hne]; [rewrite Hpre; reflexivity |].
      rewrite (proj2 (Nat.eqb_neq i j) (fun Hij => Hne (eq_sym Hij))); reflexivity. }
    split.
    { pose proof (r_nlt _ _ _ _ _ _ _ H) as Hn; apply NLT_app in Hn; destruct Hn as [Hn1 [[_ Hn2] Hn3]].
      apply NLT_app; split; [exact Hn1 | split; [split; [intros r Hr; discriminate | exact Hn2] |]].
      intros e0 r He0 Hp e' [<- | He'];
        [exact (Hn3 e0 r He0 Hp (EExec x i false) (or_introl eq_refl)) | exact (Hn3 e0 r He0 Hp e' (or_intror He'))]. }
    { intros x' i' d Hin; unfold g' in Hin; apply in_app_or in Hin.
      destruct Hin as [Hin | [Heq | Hin]].
      - apply (r_route _ _ _ _ _ _ _ H x' i' d); apply in_or_app; left; exact Hin.
      - injection Heq as <- <- _; apply (r_route _ _ _ _ _ _ _ H x i false); apply in_or_app; right; left; reflexivity.
      - apply (r_route _ _ _ _ _ _ _ H x' i' d); apply in_or_app; right; right; exact Hin. }
  Qed.

  Definition wbArch (A : St) (x : type InK) : St :=
    archSetFflags flen (archSetFpr flen A (rdOf x) ((resOf x) @% "res"))
      (Zmod.or (archFflags flen A) ((resOf x) @% "flags")).

  Lemma pendW_exec_wf : forall x i r, wfX x = true -> pendW (EExec x i false) r = Zmod.eqb (rdOf x) r.
  Proof. intros x i r Hw; unfold pendW; cbn [pendWE pendWL]; rewrite Hw, orb_false_r; reflexivity. Qed.

  Lemma relC_wb : forall g A p lp ib Ls sigma i x xs Ls',
    RelC g A p lp ib Ls sigma -> pendIn g i = x :: xs -> wfX x = true ->
    FUsHold F xlen narrow lps Ls' (setAt F xlen narrow (pendIn g) i xs) ->
    exists pre post, g = pre ++ EExec x i false :: post /\
      RelC (pre ++ EExec x i true :: post) (wbArch A x) (bitClrV p (rdOf x)) lp ib Ls' sigma.
  Proof.
    intros g A p lp ib Ls sigma i x xs Ls' H Hx Hw Hl'.
    destruct (markDone_split _ _ _ _ Hx) as [pre [post [Hg [Hpre Hpost]]]].
    exists pre, post; split; [exact Hg |].
    destruct (relC_mark _ _ _ _ _ _ _ _ _ _ _ H Hg Hpre) as [Hc [Hf [Hff [Hpe [Hpl [Hib [Hpi [Hn Hr]]]]]]]].
    set (g' := pre ++ EExec x i true :: post) in *.
    (* the completed entry is the last writer of its destination *)
    assert (Hn0 := r_nlt _ _ _ _ _ _ _ H); rewrite Hg in Hn0; apply NLT_app in Hn0; destruct Hn0 as [_ [[Hclean _] Hcross]].
    specialize (Hclean (rdOf x) ltac:(rewrite pendW_exec_wf by exact Hw; apply Zmod.eqb_refl)).
    assert (Hlast : archFpr flen (foldSem g sigma) (rdOf x) = (resOf x) @% "res").
    { rewrite Hg, foldSem_app; unfold foldSem at 1; cbn [fold_left]; fold (foldSem post (entrySem (EExec x i false) (foldSem pre sigma))).
      rewrite archFpr_foldSem_other by (intros e He; apply (Hclean e He)).
      cbn [entrySem]; unfold applyRes, wfX in *; rewrite Hw.
      apply archFpr_setFpr_same. }
    (* no other pending writer of the destination *)
    assert (Hnone : existsb (fun e => pendWE e (rdOf x)) g' = false).
    { unfold g'; rewrite existsb_app3; cbn [pendWE]; rewrite orb_false_r.
      apply orb_false_iff; split; apply existsb_false_intro; intros e He; destruct (pendWE e (rdOf x)) eqn:Hp; try reflexivity; exfalso.
      - assert (Hpw : pendW e (rdOf x) = true) by (unfold pendW; rewrite Hp; reflexivity).
        destruct (Hcross e (rdOf x) He Hpw (EExec x i false) (or_introl eq_refl)) as [Hwr _].
        cbn [writesR] in Hwr; rewrite Hw, Zmod.eqb_refl in Hwr; discriminate.
      - destruct (Hclean e He) as [Hwr _]; rewrite (pendWE_writes _ _ Hp) in Hwr; discriminate. }
    constructor.
    - exact Hc.
    - intros r Hb; rewrite Hf; unfold wbArch.
      change (archFpr flen (archSetFflags flen (archSetFpr flen A (rdOf x) ((resOf x) @% "res")) (Zmod.or (archFflags flen A) ((resOf x) @% "flags"))) r)
        with (archFpr flen (archSetFpr flen A (rdOf x) ((resOf x) @% "res")) r).
      rewrite archFpr_setFpr; destruct (Zmod.eqb_spec r (rdOf x)) as [-> | Hne]; [symmetry; exact Hlast |].
      apply (r_fpr _ _ _ _ _ _ _ H); rewrite bitOf_clrV in Hb.
      rewrite (Zmod_eqb_neq _ _ _ Hne) in Hb; exact Hb.
    - rewrite Hf; exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite Hf; exact (r_fs _ _ _ _ _ _ _ H).
    - rewrite Hf, Hff; reflexivity.
    - intros r; rewrite bitOf_clrV; destruct (Zmod.eqb_spec r (rdOf x)) as [-> | Hne]; [symmetry; exact Hnone |].
      rewrite (r_pend _ _ _ _ _ _ _ H), Hpe.
      replace (Zmod.eqb (rdOf x) r) with false by (symmetry; apply Zmod_eqb_neq; intros He; apply Hne; symmetry; exact He).
      rewrite andb_false_r, orb_false_r; reflexivity.
    - intros r; rewrite Hpl; exact (r_lpend _ _ _ _ _ _ _ H r).
    - unfold g'; apply (IntRel_swap _ pre (EExec x i false)); [reflexivity |].
      rewrite <- Hg; exact (r_iq _ _ _ _ _ _ _ H).
    - eapply FUsHold_ext; [| exact Hl']; intros j; rewrite Hpi, Hpost; reflexivity.
    - exact Hn.
    - exact Hr.
  Qed.

  Lemma relC_fus : forall g A p lp ib Ls Ls' sigma,
    RelC g A p lp ib Ls sigma -> FUsHold F xlen narrow lps Ls' (pendIn g) -> RelC g A p lp ib Ls' sigma.
  Proof. intros g A p lp ib Ls Ls' sigma [? ? ? ? ? ? ? ? ? ? ?] Hl; constructor; assumption. Qed.

  (* ===========================================================================
   * 6. PRESERVATION: WRITES, LOADS
   * =========================================================================== *)

  Lemma relC_snoc_gen : forall g A p lp ib Ls sigma e A' ib',
    RelC g A p lp ib Ls sigma ->
    entryOk (foldSem g sigma) e -> IntRel ib' (g ++ [e]) ->
    (forall r, pendWE e r = false) -> (forall r, pendWL e r = false) -> (forall j, entryPendIn j e = []) ->
    (forall x i d, e <> EExec x i d) ->
    (forall r, busyF p lp r = true -> writesR e r = false /\ readsR e r = false) ->
    (forall r, bitOf p r = false -> archFpr flen A' r = archFpr flen (entrySem e (foldSem g sigma)) r) ->
    archFrm flen A' = archFrm flen (entrySem e (foldSem g sigma)) ->
    archFs flen A' = archFs flen (entrySem e (foldSem g sigma)) ->
    archFflags flen (entrySem e (foldSem g sigma)) = Zmod.or (archFflags flen A') (Zmod.or (pendFlags g) (flagsE e)) ->
    RelC (g ++ [e]) A' p lp ib' Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma e A' ib' H Hok Hi Hwe Hwl Hpi Hne Hcl Hfpr Hfrm Hfs Hff.
    constructor.
    - apply Cons_snoc; split; [exact (r_cons _ _ _ _ _ _ _ H) | exact Hok].
    - intros r Hb; rewrite foldSem_snoc; exact (Hfpr r Hb).
    - rewrite foldSem_snoc; exact Hfrm.
    - rewrite foldSem_snoc; exact Hfs.
    - rewrite foldSem_snoc, Hff, pendFlags_app; cbn [pendFlags fold_right]; rewrite bits_or_0_r; reflexivity.
    - intros r; rewrite existsb_app; cbn [existsb]; rewrite Hwe, orb_false_r; exact (r_pend _ _ _ _ _ _ _ H r).
    - intros r; rewrite existsb_app; cbn [existsb]; rewrite Hwl, orb_false_r; exact (r_lpend _ _ _ _ _ _ _ H r).
    - exact Hi.
    - eapply FUsHold_ext; [| exact (r_fus _ _ _ _ _ _ _ H)]; intros j; rewrite pendIn_app.
      change (pendIn [e] j) with (entryPendIn j e ++ []); rewrite Hpi; cbn [app]; rewrite app_nil_r; reflexivity.
    - apply NLT_app; split; [exact (r_nlt _ _ _ _ _ _ _ H) | split; [split; [intros r Hr; unfold pendW in Hr; rewrite Hwe, Hwl in Hr; discriminate | exact I] |]].
      intros e0 r He0 Hp e' [<- | []].
      apply Hcl; rewrite (busy_existsb _ _ _ _ _ _ _ r H); apply existsb_exists; exists e0; split; assumption.
    - intros x i d Hin; apply in_app_or in Hin; destruct Hin as [Hin | [Heq | []]];
        [exact (r_route _ _ _ _ _ _ _ H _ _ _ Hin) | exfalso; apply (Hne x i d); exact Heq].
  Qed.

  Lemma relC_snoc_done : forall g A p lp ib Ls sigma e A',
    RelC g A p lp ib Ls sigma ->
    entryOk (foldSem g sigma) e -> uncE e = [] -> flagsE e = Zmod.zero ->
    (forall r, pendWE e r = false) -> (forall r, pendWL e r = false) -> (forall j, entryPendIn j e = []) ->
    (forall x i d, e <> EExec x i d) ->
    (forall r, busyF p lp r = true -> writesR e r = false /\ readsR e r = false) ->
    (forall r, bitOf p r = false -> archFpr flen A' r = archFpr flen (entrySem e (foldSem g sigma)) r) ->
    archFrm flen A' = archFrm flen (entrySem e (foldSem g sigma)) ->
    archFs flen A' = archFs flen (entrySem e (foldSem g sigma)) ->
    archFflags flen (entrySem e (foldSem g sigma)) = Zmod.or (archFflags flen A') (pendFlags g) ->
    RelC (g ++ [e]) A' p lp ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma e A' H Hok Hi Hf Hwe Hwl Hpi Hne Hcl Hfpr Hfrm Hfs Hff.
    apply (relC_snoc_gen _ _ _ _ _ _ _ _ _ _ H Hok); try assumption.
    - apply IntRel_snoc; [exact Hi | exact (r_iq _ _ _ _ _ _ _ H)].
    - rewrite Hf, bits_or_0_r; exact Hff.
  Qed.

  (* Issue of an integer-result operation: it is latched; its flags are owed. *)
  Lemma relC_issueInt : forall g A p lp ib ib' Ls sigma pkt (xv : bits xlen),
    RelC g A p lp ib Ls sigma ->
    sbOkF p lp pkt false = true -> wfX (inpOf F xlen narrow A pkt xv) = false ->
    IntRel ib' (g ++ [EInt (inpOf F xlen narrow A pkt xv) IStaged]) ->
    RelC (g ++ [EInt (inpOf F xlen narrow A pkt xv) IStaged]) (archSetFs flen A dirtyZ) p lp ib' Ls sigma.
  Proof.
    intros g A p lp ib ib' Ls sigma pkt xv H Hsb Hwf Hq.
    set (x := inpOf F xlen narrow A pkt xv) in *.
    destruct (sbOkF_true _ _ _ _ Hsb) as [Hb1 [Hb2 [Hb3 _]]].
    assert (Hx : readEq x (inpOf F xlen narrow (foldSem g sigma) pkt xv)) by (exact (inpOf_rel _ _ _ _ _ _ _ pkt xv H Hb1 Hb2 Hb3)).
    apply (relC_snoc_gen _ _ _ _ _ _ _ _ _ _ H); try reflexivity; try discriminate.
    - exact Hx.
    - exact Hq.
    - intros r Hr; split; [reflexivity |].
      cbn [readsR]; change (x @% "pkt") with pkt.
      apply readsR_intro; intros Hu E; subst r;
        [rewrite (Hb1 Hu) in Hr | rewrite (Hb2 Hu) in Hr | rewrite (Hb3 Hu) in Hr]; discriminate.
    - intros r Hr; exact (r_fpr _ _ _ _ _ _ _ H r Hr).
    - exact (r_frm _ _ _ _ _ _ _ H).
    - cbn [entrySem flagsE].
      change (Zmod.or (archFflags flen (foldSem g sigma)) ((resOf x) @% "flags") =
              Zmod.or (archFflags flen A) (Zmod.or (pendFlags g) ((resOf x) @% "flags"))).
      rewrite (r_ff _ _ _ _ _ _ _ H), !bits_or_assoc; reflexivity.
  Qed.

  (* A change of phase of an integer-result operation.  The flags it owed, if any, are applied:
   * those of the operation from `IStaged` to `IQueued`, none from `IQueued` to `IColl`. *)
  Lemma relC_intPh : forall g A p lp ib ib' Ls sigma pre post x ph ph',
    RelC g A p lp ib Ls sigma -> g = pre ++ EInt x ph :: post ->
    let g' := pre ++ EInt x ph' :: post in
    flagsE (EInt x ph') = Zmod.zero ->
    IntRel ib' g' ->
    foldSem g' sigma = foldSem g sigma /\
    RelC g' (archSetFflags flen A (Zmod.or (archFflags flen A) (flagsE (EInt x ph)))) p lp ib' Ls sigma.
  Proof.
    intros g A p lp ib ib' Ls sigma pre post x ph ph' H Hg g' Hz Hq'.
    assert (Hf : foldSem g' sigma = foldSem g sigma) by (unfold g'; rewrite Hg, !foldSem_app; reflexivity).
    split; [exact Hf |].
    constructor.
    - pose proof (r_cons _ _ _ _ _ _ _ H) as Hc; rewrite Hg in Hc; apply Cons_app in Hc; destruct Hc as [Hc1 [He Hc2]].
      apply Cons_app; split; [exact Hc1 | split; [exact He | exact Hc2]].
    - intros r Hb; rewrite Hf; exact (r_fpr _ _ _ _ _ _ _ H r Hb).
    - rewrite Hf; exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite Hf; exact (r_fs _ _ _ _ _ _ _ H).
    - rewrite Hf, (r_ff _ _ _ _ _ _ _ H), Hg; unfold g'; rewrite !pendFlags_app; cbn [pendFlags fold_right].
      fold (pendFlags post); rewrite Hz.
      change (archFflags flen (archSetFflags flen A (Zmod.or (archFflags flen A) (flagsE (EInt x ph)))))
        with (Zmod.or (archFflags flen A) (flagsE (EInt x ph))).
      apply or_swap5.
    - intros r; rewrite (r_pend _ _ _ _ _ _ _ H), Hg; unfold g'; rewrite !existsb_app3; reflexivity.
    - intros r; rewrite (r_lpend _ _ _ _ _ _ _ H), Hg; unfold g'; rewrite !existsb_app3; reflexivity.
    - exact Hq'.
    - eapply FUsHold_ext; [| exact (r_fus _ _ _ _ _ _ _ H)]; intros j; rewrite Hg; unfold g'; rewrite !pendIn_app; reflexivity.
    - pose proof (r_nlt _ _ _ _ _ _ _ H) as Hn; rewrite Hg in Hn; apply NLT_app in Hn; destruct Hn as [Hn1 [[_ Hn2] Hn3]].
      apply NLT_app; split; [exact Hn1 | split; [split; [intros r Hr; discriminate | exact Hn2] |]].
      intros e0 r He0 Hp e' [<- | He'];
        [exact (Hn3 e0 r He0 Hp (EInt x ph) (or_introl eq_refl)) | exact (Hn3 e0 r He0 Hp e' (or_intror He'))].
    - intros x' i d Hin; apply (r_route _ _ _ _ _ _ _ H x' i d); rewrite Hg.
      unfold g' in Hin; apply in_app_or in Hin; apply in_or_app; destruct Hin as [Hin | [Heq | Hin]];
        [left; exact Hin | discriminate | right; right; exact Hin].
  Qed.

  Lemma archSetFflags_or0 : forall A : St, archSetFflags flen A (Zmod.or (archFflags flen A) Zmod.zero) = A.
  Proof. intros [r [frm [ff [fs []]]]]; unfold archSetFflags, archFflags, archFrm, archFs, mkArch; cbn [Fst Snd]; rewrite bits_or_0_r; reflexivity. Qed.

  Lemma relC_writeT : forall g A p lp ib Ls sigma idx v,
    RelC g A p lp ib Ls sigma -> busyF p lp idx = false ->
    RelC (g ++ [EWrite idx v]) (writeSem F A idx v) p lp ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma idx v H Hb.
    apply (relC_snoc_done _ _ _ _ _ _ _ _ _ H); try (intros; exact I); try reflexivity; try discriminate.
    - intros r Hr; split; [cbn [writesR]; apply Zmod_eqb_neq; intros <-; congruence | reflexivity].
    - intros r Hr; cbn [entrySem]; unfold writeSem.
      change (archFpr flen (archSetFpr flen A idx v) r = archFpr flen (archSetFpr flen (foldSem g sigma) idx v) r).
      rewrite !archFpr_setFpr; destruct (Zmod.eqb r idx); [reflexivity | exact (r_fpr _ _ _ _ _ _ _ H r Hr)].
    - exact (r_frm _ _ _ _ _ _ _ H).
    - exact (r_ff _ _ _ _ _ _ _ H).
  Qed.

  Lemma relC_frm : forall g A p lp ib Ls sigma v,
    RelC g A p lp ib Ls sigma -> RelC (g ++ [EFrm v]) (frmWriteSem F A v) p lp ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma v H.
    apply (relC_snoc_done _ _ _ _ _ _ _ _ _ H); try (intros; exact I); try reflexivity; try discriminate.
    - intros r Hr; split; reflexivity.
    - intros r Hr; exact (r_fpr _ _ _ _ _ _ _ H r Hr).
    - exact (r_ff _ _ _ _ _ _ _ H).
  Qed.

  Lemma relC_fs : forall g A p lp ib Ls sigma v,
    RelC g A p lp ib Ls sigma -> RelC (g ++ [EFs v]) (fsWriteSem F A v) p lp ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma v H.
    apply (relC_snoc_done _ _ _ _ _ _ _ _ _ H); try (intros; exact I); try reflexivity; try discriminate.
    - intros r Hr; split; reflexivity.
    - intros r Hr; exact (r_fpr _ _ _ _ _ _ _ H r Hr).
    - exact (r_frm _ _ _ _ _ _ _ H).
    - exact (r_ff _ _ _ _ _ _ _ H).
  Qed.

  (* Nothing in flight: no pending flags. *)
  Lemma pendFlags_zero : forall g, (forall e, In e g -> flagsE e = Zmod.zero) -> pendFlags g = Zmod.zero.
  Proof.
    induction g as [| e g IH]; intros H; [reflexivity |]; cbn [pendFlags fold_right]; fold (pendFlags g).
    rewrite (H e (or_introl eq_refl)), IH by (intros e' He'; apply H; right; exact He'); apply bits_or_0_l.
  Qed.

  Lemma drained_pendFlags : forall g A p lp ib Ls sigma, FUsWf -> RelC g A p lp ib Ls sigma ->
    drainedF p = true -> (forall x, ~ In (EInt x IStaged) g) -> pendFlags g = Zmod.zero.
  Proof.
    intros g A p lp ib Ls sigma Hwfl H Hp Hns; unfold drainedF in Hp.
    apply pendFlags_zero; intros [x i [|] | | | | | | | x [| |]] He; try reflexivity; exfalso;
      [| exact (Hns x He)].
    assert (Hw : wfX x = true) by (apply (route_wf Hwfl x i); exact (r_route _ _ _ _ _ _ _ H _ _ _ He)).
    pose proof (r_pend _ _ _ _ _ _ _ H (rdOf x)) as Hpe.
    rewrite (bitOf_zero_eq _ _ Hp) in Hpe; symmetry in Hpe.
    assert (existsb (fun e => pendWE e (rdOf x)) g = true)
      by (apply existsb_exists; exists (EExec x i false); split; [exact He | cbn [pendWE]; rewrite Hw, Zmod.eqb_refl; reflexivity]).
    congruence.
  Qed.

  Lemma relC_fflags : forall g A p lp ib Ls sigma v,
    FUsWf -> RelC g A p lp ib Ls sigma -> drainedF p = true -> (forall x, ~ In (EInt x IStaged) g) ->
    RelC (g ++ [EFflags v]) (fflagsWriteSem F A v) p lp ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma v Hwfl H Hd Hns.
    apply (relC_snoc_done _ _ _ _ _ _ _ _ _ H); try (intros; exact I); try reflexivity; try discriminate.
    - intros r Hr; split; reflexivity.
    - intros r Hr; exact (r_fpr _ _ _ _ _ _ _ H r Hr).
    - exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite (drained_pendFlags _ _ _ _ _ _ _ Hwfl H Hd Hns), bits_or_0_r; reflexivity.
  Qed.

  Lemma relC_fcsr : forall g A p lp ib Ls sigma v,
    FUsWf -> RelC g A p lp ib Ls sigma -> drainedF p = true -> (forall x, ~ In (EInt x IStaged) g) ->
    RelC (g ++ [EFcsr v]) (fcsrWriteSem F A v) p lp ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma v Hwfl H Hd Hns.
    apply (relC_snoc_done _ _ _ _ _ _ _ _ _ H); try (intros; exact I); try reflexivity; try discriminate.
    - intros r Hr; split; reflexivity.
    - intros r Hr; exact (r_fpr _ _ _ _ _ _ _ H r Hr).
    - rewrite (drained_pendFlags _ _ _ _ _ _ _ Hwfl H Hd Hns), bits_or_0_r; reflexivity.
  Qed.

  Lemma relC_reserve : forall g A p lp ib Ls sigma rd,
    RelC g A p lp ib Ls sigma -> busyF p lp rd = false ->
    RelC (g ++ [ELoad rd None]) (archSetFs flen A dirtyZ) p (bitSetV lp rd) ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma rd H Hb.
    assert (Hnp := notbusy_nopend _ _ _ _ _ _ _ rd H Hb).
    constructor.
    - apply Cons_snoc; split; [exact (r_cons _ _ _ _ _ _ _ H) | exact I].
    - intros r Hr; rewrite foldSem_snoc; cbn [entrySem].
      change (archFpr flen A r = archFpr flen (foldSem g sigma) r).
      apply (r_fpr _ _ _ _ _ _ _ H); exact Hr.
    - rewrite foldSem_snoc; exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite foldSem_snoc; reflexivity.
    - rewrite foldSem_snoc, pendFlags_app; cbn [pendFlags fold_right flagsE entrySem].
      rewrite bits_or_0_l, bits_or_0_r; exact (r_ff _ _ _ _ _ _ _ H).
    - intros r; rewrite existsb_app; cbn [existsb pendWE]; rewrite orb_false_r; exact (r_pend _ _ _ _ _ _ _ H r).
    - intros r; rewrite existsb_app, bitOf_setV, (r_lpend _ _ _ _ _ _ _ H); cbn [existsb pendWL]; rewrite orb_false_r.
      destruct (Zmod.eqb_spec r rd) as [-> | Hne]; [rewrite Zmod.eqb_refl, orb_true_r; reflexivity |].
      rewrite (Zmod_eqb_neq _ rd r (fun He => Hne (eq_sym He))), orb_false_r; reflexivity.
    - apply IntRel_snoc; [reflexivity | exact (r_iq _ _ _ _ _ _ _ H)].
    - eapply FUsHold_ext; [| exact (r_fus _ _ _ _ _ _ _ H)]; intros j; rewrite pendIn_app.
      change (pendIn [ELoad rd None] j) with (@nil (type InK)); rewrite app_nil_r; reflexivity.
    - apply NLT_app; split; [exact (r_nlt _ _ _ _ _ _ _ H) | split; [split; [intros r Hr e' [] | exact I] |]].
      intros e0 r He0 Hp e' [<- | []]; split; [| reflexivity].
      cbn [writesR]; apply Zmod_eqb_neq; intros <-; rewrite (Hnp e0 He0) in Hp; discriminate.
    - intros x i d Hin; apply in_app_or in Hin; destruct Hin as [Hin | [Heq | []]];
        [exact (r_route _ _ _ _ _ _ _ H _ _ _ Hin) | discriminate].
  Qed.

  Lemma relC_fill : forall g A p lp ib Ls sigma rd v,
    RelC g A p lp ib Ls sigma -> bitOf lp rd = true ->
    exists pre post, g = pre ++ ELoad rd None :: post /\
      RelC (pre ++ ELoad rd (Some v) :: post) (archSetFpr flen A rd v) p (bitClrV lp rd) ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma rd v H Hl.
    rewrite (r_lpend _ _ _ _ _ _ _ H) in Hl; apply existsb_exists in Hl; destruct Hl as [e [He Hpe]].
    destruct e as [| rd' [w |] | | | | | |]; cbn [pendWL] in Hpe; try discriminate.
    apply Zmod.eqb_eq in Hpe; subst rd'.
    destruct (in_split _ _ He) as [pre [post Hg]].
    exists pre, post; split; [exact Hg |].
    set (tp := foldSem pre sigma).
    assert (Hn0 := r_nlt _ _ _ _ _ _ _ H); rewrite Hg in Hn0; apply NLT_app in Hn0; destruct Hn0 as [_ [[Hclean _] Hcross]].
    specialize (Hclean rd ltac:(unfold pendW; cbn [pendWE pendWL]; apply Zmod.eqb_refl)).
    assert (Hag : agreeExcept rd (foldSem g sigma) (foldSem (pre ++ ELoad rd (Some v) :: post) sigma)).
    { rewrite Hg, !foldSem_app; unfold foldSem at 1 3; cbn [fold_left entrySem].
      apply agreeExcept_foldSem; split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
      intros r Hr; unfold writeSem; change (archFpr flen tp r = archFpr flen (archSetFpr flen tp rd v) r).
      symmetry; apply archFpr_setFpr_other; exact Hr. }
    assert (Hlast : archFpr flen (foldSem (pre ++ ELoad rd (Some v) :: post) sigma) rd = v).
    { rewrite foldSem_app; unfold foldSem at 1; cbn [fold_left entrySem].
      rewrite archFpr_foldSem_other by (intros e' He'; apply (Hclean e' He')).
      unfold writeSem; apply archFpr_setFpr_same. }
    destruct Hag as [Hfrm [Hff [Hfs Hfpr]]].
    constructor.
    - pose proof (r_cons _ _ _ _ _ _ _ H) as Hc; rewrite Hg in Hc; apply Cons_app in Hc; destruct Hc as [Hc1 [_ Hc2]].
      apply Cons_app; split; [exact Hc1 | split; [exact I |]].
      eapply (Cons_agree rd); [| intros e' He'; apply (Hclean e' He') | exact Hc2].
      split; [reflexivity | split; [reflexivity | split; [reflexivity |]]].
      intros r Hr; unfold writeSem; change (archFpr flen (foldSem pre sigma) r = archFpr flen (archSetFpr flen (foldSem pre sigma) rd v) r).
      symmetry; apply archFpr_setFpr_other; exact Hr.
    - intros r Hb; rewrite archFpr_setFpr; destruct (Zmod.eqb_spec r rd) as [-> | Hne]; [symmetry; exact Hlast |].
      rewrite <- (Hfpr r Hne); apply (r_fpr _ _ _ _ _ _ _ H); exact Hb.
    - rewrite <- Hfrm; exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite <- Hfs; exact (r_fs _ _ _ _ _ _ _ H).
    - rewrite <- Hff, (r_ff _ _ _ _ _ _ _ H), Hg, !pendFlags_app; reflexivity.
    - intros r; rewrite (r_pend _ _ _ _ _ _ _ H), Hg, !existsb_app3; reflexivity.
    - intros r; rewrite bitOf_clrV, (r_lpend _ _ _ _ _ _ _ H), Hg, !existsb_app3; cbn [pendWL].
      destruct (Zmod.eqb_spec r rd) as [-> | Hne]; [| rewrite (Zmod_eqb_neq _ rd r (fun He => Hne (eq_sym He))); reflexivity].
      rewrite orb_false_r; symmetry; apply orb_false_iff; split; apply existsb_false_intro; intros e' He'.
      + destruct (pendWL e' rd) eqn:Hp; [| reflexivity]; exfalso.
        assert (Hpw : pendW e' rd = true) by (unfold pendW; rewrite Hp, orb_true_r; reflexivity).
        destruct (Hcross e' rd He' Hpw (ELoad rd None) (or_introl eq_refl)) as [Hw _].
        cbn [writesR] in Hw; rewrite Zmod.eqb_refl in Hw; discriminate.
      + destruct (pendWL e' rd) eqn:Hp; [| reflexivity]; exfalso.
        destruct (Hclean e' He') as [Hw _]; rewrite (pendWL_writes _ _ Hp) in Hw; discriminate.
    - apply (IntRel_swap _ pre (ELoad rd None)); [reflexivity |].
      rewrite <- Hg; exact (r_iq _ _ _ _ _ _ _ H).
    - eapply FUsHold_ext; [| exact (r_fus _ _ _ _ _ _ _ H)]; intros j; rewrite Hg, !pendIn_app; reflexivity.
    - pose proof (r_nlt _ _ _ _ _ _ _ H) as Hn; rewrite Hg in Hn; apply NLT_app in Hn; destruct Hn as [Hn1 [[_ Hn2] Hn3]].
      apply NLT_app; split; [exact Hn1 | split; [split; [intros r Hr; discriminate | exact Hn2] |]].
      intros e0 r He0 Hp e' [<- | He'];
        [exact (Hn3 e0 r He0 Hp (ELoad rd None) (or_introl eq_refl)) | exact (Hn3 e0 r He0 Hp e' (or_intror He'))].
    - intros x i d Hin; apply (r_route _ _ _ _ _ _ _ H x i d); rewrite Hg.
      apply in_app_or in Hin; apply in_or_app; destruct Hin as [Hin | [Heq | Hin]];
        [left; exact Hin | discriminate | right; right; exact Hin].
  Qed.

  (* A reserved load that is given up: its entry becomes "`fs` was set to Dirty", which is all a
   * reservation does to the spec state. *)
  Lemma relC_cancel : forall g A p lp ib Ls sigma rd,
    RelC g A p lp ib Ls sigma -> bitOf lp rd = true ->
    exists pre post, g = pre ++ ELoad rd None :: post /\
      foldSem (pre ++ EFs dirtyZ :: post) sigma = foldSem g sigma /\
      RelC (pre ++ EFs dirtyZ :: post) A p (bitClrV lp rd) ib Ls sigma.
  Proof.
    intros g A p lp ib Ls sigma rd H Hl.
    rewrite (r_lpend _ _ _ _ _ _ _ H) in Hl; apply existsb_exists in Hl; destruct Hl as [e [He Hpe]].
    destruct e as [| rd' [w |] | | | | | |]; cbn [pendWL] in Hpe; try discriminate.
    apply Zmod.eqb_eq in Hpe; subst rd'.
    destruct (in_split _ _ He) as [pre [post Hg]].
    exists pre, post; split; [exact Hg |].
    set (g' := pre ++ EFs dirtyZ :: post).
    assert (Hf : foldSem g' sigma = foldSem g sigma) by (unfold g'; rewrite Hg, !foldSem_app; reflexivity).
    split; [exact Hf |].
    assert (Hn0 := r_nlt _ _ _ _ _ _ _ H); rewrite Hg in Hn0; apply NLT_app in Hn0; destruct Hn0 as [_ [[Hclean _] Hcross]].
    specialize (Hclean rd ltac:(unfold pendW; cbn [pendWE pendWL]; apply Zmod.eqb_refl)).
    constructor.
    - pose proof (r_cons _ _ _ _ _ _ _ H) as Hc; rewrite Hg in Hc; apply Cons_app in Hc; destruct Hc as [Hc1 [_ Hc2]].
      apply Cons_app; split; [exact Hc1 | split; [exact I | exact Hc2]].
    - intros r Hb; rewrite Hf; exact (r_fpr _ _ _ _ _ _ _ H r Hb).
    - rewrite Hf; exact (r_frm _ _ _ _ _ _ _ H).
    - rewrite Hf; exact (r_fs _ _ _ _ _ _ _ H).
    - rewrite Hf, (r_ff _ _ _ _ _ _ _ H), Hg; unfold g'; rewrite !pendFlags_app; reflexivity.
    - intros r; rewrite (r_pend _ _ _ _ _ _ _ H), Hg; unfold g'; rewrite !existsb_app3; reflexivity.
    - intros r; unfold g'; rewrite bitOf_clrV, (r_lpend _ _ _ _ _ _ _ H), Hg, !existsb_app3; cbn [pendWL].
      destruct (Zmod.eqb_spec r rd) as [-> | Hne]; [| rewrite (Zmod_eqb_neq _ rd r (fun He' => Hne (eq_sym He'))); reflexivity].
      rewrite orb_false_r; symmetry; apply orb_false_iff; split; apply existsb_false_intro; intros e' He'.
      + destruct (pendWL e' rd) eqn:Hp; [| reflexivity]; exfalso.
        assert (Hpw : pendW e' rd = true) by (unfold pendW; rewrite Hp, orb_true_r; reflexivity).
        destruct (Hcross e' rd He' Hpw (ELoad rd None) (or_introl eq_refl)) as [Hw _].
        cbn [writesR] in Hw; rewrite Zmod.eqb_refl in Hw; discriminate.
      + destruct (pendWL e' rd) eqn:Hp; [| reflexivity]; exfalso.
        destruct (Hclean e' He') as [Hw _]; rewrite (pendWL_writes _ _ Hp) in Hw; discriminate.
    - unfold g'; apply (IntRel_swap _ pre (ELoad rd None)); [reflexivity |].
      rewrite <- Hg; exact (r_iq _ _ _ _ _ _ _ H).
    - eapply FUsHold_ext; [| exact (r_fus _ _ _ _ _ _ _ H)]; intros j; rewrite Hg; unfold g'; rewrite !pendIn_app; reflexivity.
    - pose proof (r_nlt _ _ _ _ _ _ _ H) as Hn; rewrite Hg in Hn; apply NLT_app in Hn; destruct Hn as [Hn1 [[_ Hn2] Hn3]].
      apply NLT_app; split; [exact Hn1 | split; [split; [intros r Hr; discriminate | exact Hn2] |]].
      intros e0 r He0 Hp e' [<- | He']; [split; reflexivity | exact (Hn3 e0 r He0 Hp e' (or_intror He'))].
    - intros x i d Hin; apply (r_route _ _ _ _ _ _ _ H x i d); rewrite Hg.
      unfold g' in Hin; apply in_app_or in Hin; apply in_or_app; destruct Hin as [Hin | [Heq | Hin]];
        [left; exact Hin | discriminate | right; right; exact Hin].
  Qed.

  (* ===========================================================================
   * 7. THE STATE AFTER A WRITE-BACK
   * =========================================================================== *)

  Local Abbreviation mkS := (mkIT F xlen narrow nint ls).

  Lemma wbUpdO_eq : forall A p lp ib Ls (o : type (Option (FUOutK F xlen))) x,
    o @% "data" = fuSpec F xlen wlen narrow x ->
    wbUpdO F xlen narrow nint lps (mkS A (mkCtl p lp ib) Ls) o = mkS (wbArch A x) (mkCtl (bitClrV p (rdOf x)) lp ib) Ls.
  Proof.
    intros A p lp ib Ls [d [v []]] x Hd; cbn in Hd; subst d.
    unfold wbUpdO, mkIT, wbArch; cbn [Fst Snd]; rewrite evalExpr_Or2; reflexivity.
  Qed.
End RelFpu.
