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
 * Behaviour of the pipelined FPU's actions (`ImplFpuLemmas.v`).
 *
 * The impl state is `(A ,, (C ,, (Ls ,, tt)))`: architectural state `A`, control block
 * `C = (pend ,, (lpend ,, (ib ,, tt)))` with the integer-result block `ib = (intq ,, (stage ,, tt))`,
 * fu states `Ls`.  With fus given as `FUP`s (fu + view), `FUsHold lps Ls f` says fu `i` holds
 * `f i`; `IntqHolds ib q s` says the integer queue holds the entries `q`, oldest first, and the
 * latch holds `s` (at most one operation).
 *
 * Forward lemmas (from `evalActionPropGen`, for every environment):
 * - lifting: `ev_liftArch`, `ev_liftCtl`, `ev_liftCtl_fwd`, `ev_liftFUs`;
 * - the integer queue: `ev_intqCanEnq`, `intqEnq_fwd`, `intqFirst_fwd`, `intqDeq_fwd`; the
 *   latch: `ev_stageCanEnq`, `ev_stageEmpty`, `stageEnq_fwd`, `stageFirst_fwd`, `stageDeq_fwd`;
 *   the rule that computes the latched operation: `intCompRule_fwd`;
 * - fu lists: `tryEnqFUs_fwd` (enqueue into the routed fu);
 * - fu rules: `fusRules_fwd` (each rule is a fu-internal step or a write-back).
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool Arith.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics Composition Theorems HelperLemmas.
From Common Require Import ShiftFifo ImplStaged.
From Common Require Import Util.
From Fpu Require Import FpCore ImplFpuUnits FpuArch SpecFpu FpuFU ImplFpu.
From Common Require Import FifoGen.
From Common Require Import UtilLemmas.
From Fpu Require Import FpuArchLemmas SpecFpuLemmas FpuFUProof BitVecLemmas ToIntShiftProof.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope guru_scope.
Local Open Scope list_scope.

Lemma evalActionPropGen_liftAction_child2Path :
  forall {name c0 c1 c2 cs k} {env : Env (Node name (c0 :: c1 :: c2 :: cs))} (a : @Action type c2 k) sc0 sc1 sc2 scs P,
    evalActionPropGen env (@liftAction type (Node name (c0 :: c1 :: c2 :: cs)) child2Path k a) (sc0 ,, (sc1 ,, (sc2 ,, scs))) P <->
    @evalActionPropGen c2 (subEnv child2Path env (sc0 ,, (sc1 ,, (sc2 ,, scs)))) k a sc2 (fun sc2' r => P (sc0 ,, (sc1 ,, (sc2' ,, scs))) r).
Proof.
  intros name c0 c1 c2 cs k env a sc0 sc1 sc2 scs P.
  exact (evalActionPropGen_liftAction child2Path a (sc0 ,, (sc1 ,, (sc2 ,, scs))) P).
Qed.

(* One-step evaluation of action constructors (head position only). *)
Lemma ev_LetAction : forall {t} (env : Env t) s {k k'} (a : Action type t k') (cont : type k' -> Action type t k) S Q,
  evalActionPropGen env (LetAction s a cont) S Q <-> evalActionPropGen env a S (fun S' r => evalActionPropGen env (cont r) S' Q).
Proof. reflexivity. Qed.

Lemma ev_IfElse_fwd : forall {t} (env : Env t) s (p : Expr type Bool) {k k'} (tb fb : Action type t k')
  (cont : type k' -> Action type t k) S Q,
  evalActionPropGen env (IfElse s p tb fb cont) S Q ->
  (evalExpr p = true /\ evalActionPropGen env tb S (fun S' r => evalActionPropGen env (cont r) S' Q)) \/
  (evalExpr p = false /\ evalActionPropGen env fb S (fun S' r => evalActionPropGen env (cont r) S' Q)).
Proof. intros t env s p k k' tb fb cont S Q H; cbn [evalActionPropGen] in H; destruct (evalExpr p); auto. Qed.

(* ===========================================================================
 * 1. CONTROL BLOCK
 * =========================================================================== *)

Section CtlLemmas.
  Variable SK : Kind.
  Variable xlen : Z.
  Variable nint : nat.

  Local Abbreviation QK := (IntEntK xlen).
  Local Abbreviation CT := (ctlTree SK xlen nint).
  Local Abbreviation QT := (intqTree xlen nint).
  Local Abbreviation GT := (stageTree SK).
  Local Abbreviation NT := (intTree SK xlen nint).

  Definition CtlSt : Type := TreeState ElemState CT.
  (* The integer-result block: the queue and the latched operation. *)
  Definition IntqSt : Type := TreeState ElemState NT.
  Definition mkCtl (p lp : bits RegVecSz) (iq : IntqSt) : CtlSt := (p ,, (lp ,, (iq ,, tt))).

  Definition ibQ (ib : IntqSt) : TreeState ElemState QT := ib.(Fst).
  Definition ibS (ib : IntqSt) : TreeState ElemState GT := ib.(Snd).(Fst).
  Definition mkInt (f : TreeState ElemState QT) (g : TreeState ElemState GT) : IntqSt := (f ,, (g ,, tt)).

  (* The integer queue holds `q`, oldest first; the latch holds `s` (at most one). *)
  Definition IntqHolds (ib : IntqSt) (q : list (type QK)) (s : list (type SK)) : Prop :=
    (@fifo_wf nint QK (ibQ ib) /\ fifo_to_list (ibQ ib) = q) /\
    (@fifo_wf 1 SK (ibS ib) /\ fifo_to_list (ibS ib) = s).

  Definition intqCanEnqV (q : list (type QK)) : bool := negb (Nat.eqb (Datatypes.length q) nint).
  Definition stageCanEnqV (s : list (type SK)) : bool := negb (Nat.eqb (Datatypes.length s) 1).
  Definition stageEmptyV (s : list (type SK)) : bool := match s with [] => true | _ => false end.

  Context {env : Env CT}.
  Variable p lp : bits RegVecSz.
  Variable iq : IntqSt.

  Lemma ev_ctlReadPend : forall P, evalActionPropGen env (ctlReadPend SK xlen nint type) (mkCtl p lp iq) P <-> P (mkCtl p lp iq) p.
  Proof. reflexivity. Qed.
  Lemma ev_ctlReadLpend : forall P, evalActionPropGen env (ctlReadLpend SK xlen nint type) (mkCtl p lp iq) P <-> P (mkCtl p lp iq) lp.
  Proof. reflexivity. Qed.
  Lemma ev_ctlWritePend : forall v P, evalActionPropGen env (ctlWritePend SK xlen nint type v) (mkCtl p lp iq) P <-> P (mkCtl (evalExpr v) lp iq) Zmod.zero.
  Proof. reflexivity. Qed.
  Lemma ev_ctlWriteLpend : forall v P, evalActionPropGen env (ctlWriteLpend SK xlen nint type v) (mkCtl p lp iq) P <-> P (mkCtl p (evalExpr v) iq) Zmod.zero.
  Proof. reflexivity. Qed.

  (* An action on the queue, or on the latch, leaves the other alone. *)
  Lemma ev_liftIntq : forall {k} (a : Action type QT k) (ib : IntqSt) P,
    evalActionPropGen env (liftIntq SK xlen nint type a) (mkCtl p lp ib) P ->
    exists env', evalActionPropGen env' a (ibQ ib) (fun f' r => P (mkCtl p lp (mkInt f' (ibS ib))) r).
  Proof.
    intros k a [f [g []]] P; unfold liftIntq, liftInt, mkCtl, ctlTree, intTree.
    rewrite evalActionPropGen_liftAction_child2Path, evalActionPropGen_liftAction_child0Path.
    intros H; eexists; exact H.
  Qed.

  Lemma ev_liftStage : forall {k} (a : Action type GT k) (ib : IntqSt) P,
    evalActionPropGen env (liftStage SK xlen nint type a) (mkCtl p lp ib) P ->
    exists env', evalActionPropGen env' a (ibS ib) (fun g' r => P (mkCtl p lp (mkInt (ibQ ib) g')) r).
  Proof.
    intros k a [f [g []]] P; unfold liftStage, liftInt, mkCtl, ctlTree, intTree.
    rewrite evalActionPropGen_liftAction_child2Path, evalActionPropGen_liftAction_child1Path.
    intros H; eexists; exact H.
  Qed.

  (* --- The queue --- *)

  Lemma ev_intqCanEnq : forall (ib : IntqSt) q s, IntqHolds ib q s -> forall P,
    evalActionPropGen env (intqCanEnq SK xlen nint type) (mkCtl p lp ib) P <-> P (mkCtl p lp ib) (intqCanEnqV q).
  Proof.
    intros [f [g []]] q s [[Hwf <-] _] P; unfold intqCanEnq, liftIntq, liftInt, mkCtl, ctlTree, intTree.
    rewrite evalActionPropGen_liftAction_child2Path, evalActionPropGen_liftAction_child0Path; cbn [evalActionPropGen].
    rewrite (@evalActionPropGen_isFull_iff nint QK _ f _ Hwf); reflexivity.
  Qed.

  Lemma intqEnq_fwd : forall (ib : IntqSt) q s (v : type QK) P,
    IntqHolds ib q s -> intqCanEnqV q = true ->
    evalActionPropGen env (intqEnq SK xlen nint type v) (mkCtl p lp ib) P ->
    exists ib', P (mkCtl p lp ib') Zmod.zero /\ IntqHolds ib' (q ++ [v]) s.
  Proof.
    intros ib q s v P [[Hwf <-] Hs] Hc H; apply ev_liftIntq in H; destruct H as [env' H].
    rewrite (@evalActionPropGen_enq_iff nint QK) in H.
    eexists; split; [exact H |]; split; [| exact Hs]; split; [apply fifo_wf_enq; exact Hwf |].
    apply fifo_to_list_enq; [exact Hwf |].
    pose proof (@length_fifo_to_list_le nint QK (ibQ ib) Hwf) as Hle.
    unfold intqCanEnqV in Hc; apply negb_true_iff, Nat.eqb_neq in Hc; lia.
  Qed.

  Lemma intqFirst_fwd : forall (ib : IntqSt) q s P,
    IntqHolds ib q s ->
    evalActionPropGen env (intqFirst SK xlen nint type) (mkCtl p lp ib) P ->
    exists o : type (Option QK), P (mkCtl p lp ib) o /\
      (o @% "valid" = true -> exists x rest, q = x :: rest /\ o @% "data" = x).
  Proof.
    intros [f [g []]] q s P [[Hwf <-] _] H; apply ev_liftIntq in H; destruct H as [env' H].
    rewrite (@evalActionPropGen_first_iff nint QK) in H.
    eexists; split; [exact H |]; intros Hv.
    change ((@fifoFirstVal nint QK f).(Snd).(Fst) = true) in Hv.
    rewrite (@fifoFirstVal_valid nint QK f Hwf) in Hv.
    change (ibQ (f ,, (g ,, tt))) with f.
    destruct (fifo_to_list f) as [| x rest] eqn:Hl; [discriminate Hv |].
    exists x, rest; split; [reflexivity | exact (@fifoFirstVal_data nint QK f x rest Hl)].
  Qed.

  Lemma intqDeq_fwd : forall (ib : IntqSt) x rest s P,
    IntqHolds ib (x :: rest) s ->
    evalActionPropGen env (intqDeq SK xlen nint type) (mkCtl p lp ib) P ->
    exists ib', P (mkCtl p lp ib') Zmod.zero /\ IntqHolds ib' rest s.
  Proof.
    intros ib x rest s P [[Hwf Hl] Hs] H; apply ev_liftIntq in H; destruct H as [env' H].
    rewrite (@evalActionPropGen_deq_iff nint QK) in H.
    eexists; split; [exact H |]; split; [| exact Hs]; split; [apply fifo_wf_deq; exact Hwf |].
    change (ibQ (mkInt (fifoDeqState (ibQ ib)) (ibS ib))) with (fifoDeqState (ibQ ib)).
    rewrite (@fifo_to_list_deq nint QK (ibQ ib) Hwf), Hl; reflexivity.
  Qed.

  (* --- The latch --- *)

  Lemma ev_stageCanEnq : forall (ib : IntqSt) q s, IntqHolds ib q s -> forall P,
    evalActionPropGen env (stageCanEnq SK xlen nint type) (mkCtl p lp ib) P <-> P (mkCtl p lp ib) (stageCanEnqV s).
  Proof.
    intros [f [g []]] q s [_ [Hwf <-]] P; unfold stageCanEnq, liftStage, liftInt, mkCtl, ctlTree, intTree.
    rewrite evalActionPropGen_liftAction_child2Path, evalActionPropGen_liftAction_child1Path; cbn [evalActionPropGen].
    rewrite (@evalActionPropGen_isFull_iff 1 SK _ g _ Hwf); reflexivity.
  Qed.

  Lemma ev_stageEmpty : forall (ib : IntqSt) q s, IntqHolds ib q s -> forall P,
    evalActionPropGen env (stageEmpty SK xlen nint type) (mkCtl p lp ib) P <-> P (mkCtl p lp ib) (stageEmptyV s).
  Proof.
    intros [f [g []]] q s [_ [Hwf <-]] P; unfold stageEmpty, liftStage, liftInt, mkCtl, ctlTree, intTree.
    rewrite evalActionPropGen_liftAction_child2Path, evalActionPropGen_liftAction_child1Path.
    rewrite (@evalActionPropGen_isEmpty_iff 1 SK _ g _ Hwf); reflexivity.
  Qed.

  Lemma stageEnq_fwd : forall (ib : IntqSt) q s (v : type SK) P,
    IntqHolds ib q s -> stageCanEnqV s = true ->
    evalActionPropGen env (stageEnq SK xlen nint type v) (mkCtl p lp ib) P ->
    exists ib', P (mkCtl p lp ib') Zmod.zero /\ IntqHolds ib' q (s ++ [v]).
  Proof.
    intros ib q s v P [Hq [Hwf <-]] Hc H; apply ev_liftStage in H; destruct H as [env' H].
    rewrite (@evalActionPropGen_enq_iff 1 SK) in H.
    eexists; split; [exact H |]; split; [exact Hq |]; split; [apply fifo_wf_enq; exact Hwf |].
    apply fifo_to_list_enq; [exact Hwf |].
    pose proof (@length_fifo_to_list_le 1 SK (ibS ib) Hwf) as Hle.
    unfold stageCanEnqV in Hc; apply negb_true_iff, Nat.eqb_neq in Hc; lia.
  Qed.

  Lemma stageFirst_fwd : forall (ib : IntqSt) q s P,
    IntqHolds ib q s ->
    evalActionPropGen env (stageFirst SK xlen nint type) (mkCtl p lp ib) P ->
    exists o : type (Option SK), P (mkCtl p lp ib) o /\
      (o @% "valid" = true -> exists x rest, s = x :: rest /\ o @% "data" = x).
  Proof.
    intros [f [g []]] q s P [_ [Hwf <-]] H; apply ev_liftStage in H; destruct H as [env' H].
    rewrite (@evalActionPropGen_first_iff 1 SK) in H.
    eexists; split; [exact H |]; intros Hv.
    change ((@fifoFirstVal 1 SK g).(Snd).(Fst) = true) in Hv.
    rewrite (@fifoFirstVal_valid 1 SK g Hwf) in Hv.
    change (ibS (f ,, (g ,, tt))) with g.
    destruct (fifo_to_list g) as [| x rest] eqn:Hl; [discriminate Hv |].
    exists x, rest; split; [reflexivity | exact (@fifoFirstVal_data 1 SK g x rest Hl)].
  Qed.

  Lemma stageDeq_fwd : forall (ib : IntqSt) q x rest P,
    IntqHolds ib q (x :: rest) ->
    evalActionPropGen env (stageDeq SK xlen nint type) (mkCtl p lp ib) P ->
    exists ib', P (mkCtl p lp ib') Zmod.zero /\ IntqHolds ib' q rest.
  Proof.
    intros ib q x rest P [Hq [Hwf Hl]] H; apply ev_liftStage in H; destruct H as [env' H].
    rewrite (@evalActionPropGen_deq_iff 1 SK) in H.
    eexists; split; [exact H |]; split; [exact Hq |]; split; [apply fifo_wf_deq; exact Hwf |].
    change (ibS (mkInt (ibQ ib) (fifoDeqState (ibS ib)))) with (fifoDeqState (ibS ib)).
    rewrite (@fifo_to_list_deq 1 SK (ibS ib) Hwf), Hl; reflexivity.
  Qed.

  (* The latch holds at most one operation. *)
  Lemma IntqHolds_stage_le : forall (ib : IntqSt) q s, IntqHolds ib q s -> (Datatypes.length s <= 1)%nat.
  Proof. intros ib q s [_ [Hwf <-]]; exact (@length_fifo_to_list_le 1 SK (ibS ib) Hwf). Qed.

  Lemma IntqHolds_init : forall ib : IntqSt, InitStateConsistent NT ib -> IntqHolds ib [] [].
  Proof.
    intros [f [g []]] Hi; cbn [intTree InitStateConsistent] in Hi; destruct Hi as [Hf [Hg _]].
    split; split.
    - exact (@InitStateConsistent_fifo_wf nint QK f Hf).
    - exact (@InitStateConsistent_fifo_to_list nint QK f Hf).
    - exact (@InitStateConsistent_fifo_wf 1 SK g Hg).
    - exact (@InitStateConsistent_fifo_to_list 1 SK g Hg).
  Qed.
End CtlLemmas.

Arguments mkCtl {SK xlen nint} p lp iq.

(* ===========================================================================
 * 2. LIFTING INTO THE IMPL TREE
 * =========================================================================== *)

Section Lift.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Local Abbreviation ISK := (IntStK (fmtW F) narrow).
  Variable nint : nat.
  Variable ls : list (FU F xlen narrow).

  Local Abbreviation IT := (implTree F xlen narrow nint ls).
  Local Abbreviation LsSt := (TreeState ElemState (fusTree F xlen narrow ls)).

  Definition mkIT (A : ArchSt flen) (C : CtlSt ISK xlen nint) (Ls : LsSt) : TreeState ElemState IT := (A ,, (C ,, (Ls ,, tt))).

  Lemma ev_liftArch : forall {k} (a : Action type (fpuArchTree flen) k) (g : ArchSt flen -> ArchSt flen) (h : ArchSt flen -> type k),
    (forall env' s P, evalActionPropGen env' a s P <-> P (g s) (h s)) ->
    forall (env : Env IT) A C Ls Q,
      evalActionPropGen env (liftArch F xlen narrow nint ls type a) (mkIT A C Ls) Q <-> Q (mkIT (g A) C Ls) (h A).
  Proof.
    intros k a g h Ha env A C Ls Q; unfold liftArch, mkIT, implTree.
    rewrite evalActionPropGen_liftAction_child0Path, Ha; reflexivity.
  Qed.

  Lemma ev_liftCtl : forall {k} (a : Action type (ctlTree ISK xlen nint) k) (g : CtlSt ISK xlen nint -> CtlSt ISK xlen nint) (h : CtlSt ISK xlen nint -> type k) C,
    (forall env' P, evalActionPropGen env' a C P <-> P (g C) (h C)) ->
    forall (env : Env IT) A Ls Q,
      evalActionPropGen env (liftCtl F xlen narrow nint ls type a) (mkIT A C Ls) Q <-> Q (mkIT A (g C) Ls) (h C).
  Proof.
    intros k a g h C Ha env A Ls Q; unfold liftCtl, mkIT, implTree.
    rewrite evalActionPropGen_liftAction_child1Path, Ha; reflexivity.
  Qed.

  Lemma ev_liftCtl_fwd : forall {k} (a : Action type (ctlTree ISK xlen nint) k) (env : Env IT) A C Ls Q,
    evalActionPropGen env (liftCtl F xlen narrow nint ls type a) (mkIT A C Ls) Q ->
    exists env', evalActionPropGen env' a C (fun C' r => Q (mkIT A C' Ls) r).
  Proof.
    intros k a env A C Ls Q H; unfold liftCtl, mkIT, implTree in *.
    rewrite evalActionPropGen_liftAction_child1Path in H; eexists; exact H.
  Qed.

  Lemma ev_liftFUs : forall {k} (a : Action type (fusTree F xlen narrow ls) k) (env : Env IT) A C Ls Q,
    evalActionPropGen env (liftFUs F xlen narrow nint ls type a) (mkIT A C Ls) Q ->
    exists env', evalActionPropGen env' a Ls (fun Ls' r => Q (mkIT A C Ls') r).
  Proof.
    intros k a env A C Ls Q H; unfold liftFUs, mkIT, implTree in *.
    rewrite evalActionPropGen_liftAction_child2Path in H; eexists; exact H.
  Qed.
End Lift.

(* Arch-action lemmas as `(g, h)` pairs for `ev_liftArch`. *)
Section ArchPairs.
  Variable flen : Z.
  Lemma evp_archReadFpr : forall idx env' (s : ArchSt flen) P,
    evalActionPropGen env' (archReadFpr flen type idx) s P <-> P s (archFpr flen s (evalExpr idx)).
  Proof. intros; apply evalActionPropGen_archReadFpr. Qed.
End ArchPairs.

(* ===========================================================================
 * 3. LANE LISTS
 * =========================================================================== *)

Section FUs.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Local Abbreviation ISK := (IntStK (fmtW F) narrow).
  Variable nint : nat.

  Local Abbreviation FUP := (FUP F xlen narrow).
  Local Abbreviation InK := (FUInK F xlen narrow).
  Local Abbreviation fuL := (fuL F xlen narrow).
  Local Abbreviation fuV := (fuV F xlen narrow).

  Definition FUOkP (p : FUP) : Prop := FUOk F xlen wlen narrow (fuL p) (fuV p).

  Fixpoint FUsHold (lps : list FUP) :
    TreeState ElemState (fusTree F xlen narrow (map fuL lps)) -> (nat -> list (type InK)) -> Prop :=
    match lps return TreeState ElemState (fusTree F xlen narrow (map fuL lps)) -> (nat -> list (type InK)) -> Prop with
    | nil => fun _ _ => True
    | p :: rest => fun s f =>
        lvHolds F xlen narrow (fuL p) (fuV p) s.(Fst) (f 0%nat) /\ FUsHold rest s.(Snd).(Fst) (fun i => f (S i))
    end.

  Lemma FUsHold_ext : forall lps s f g, (forall i, f i = g i) -> FUsHold lps s f -> FUsHold lps s g.
  Proof.
    induction lps as [| p rest IH]; intros s f g Hfg H; [exact I |].
    destruct H as [H0 H1]; split; [rewrite <- Hfg; exact H0 | apply (IH _ _ _ (fun i => Hfg (S i)) H1)].
  Qed.

  (* The fu a packet is routed to: the first one accepting it. *)
  Fixpoint route (lps : list FUP) (pkt : type (FpuPktK narrow)) : option nat :=
    match lps with
    | nil => None
    | p :: rest => if acceptsF F xlen narrow (fuL p) pkt then Some 0%nat else option_map S (route rest pkt)
    end.

  Definition setAt (f : nat -> list (type InK)) (i : nat) (xs : list (type InK)) : nat -> list (type InK) :=
    fun j => if Nat.eqb j i then xs else f j.

  Lemma setAt_shift : forall f i xs j, setAt f (S i) xs (S j) = setAt (fun k => f (S k)) i xs j.
  Proof. reflexivity. Qed.

  Lemma setAt_0_shift : forall f xs j, setAt f 0 xs (S j) = f (S j).
  Proof. reflexivity. Qed.

  Lemma tryEnqFUs_fwd : forall lps (env : Env (fusTree F xlen narrow (map fuL lps))) s f go pkt (inp : type InK) Q,
    Forall FUOkP lps -> FUsHold lps s f -> inp @% "pkt" = pkt ->
    evalActionPropGen env (tryEnqFUs F xlen narrow type (map fuL lps) go pkt inp) s Q ->
    exists s' (b : bool), Q s' b /\
      (b = false -> s' = s) /\
      (b = true -> go = true /\ exists i, route lps pkt = Some i /\ FUsHold lps s' (setAt f i (f i ++ [inp]))).
  Proof.
    induction lps as [| p rest IH]; intros env s f go pkt inp Q Hok Hh Hpkt H.
    - cbn [tryEnqFUs map evalActionPropGen] in H.
      exists s, false; split; [exact H | split; [reflexivity | discriminate]].
    - apply Forall_cons_iff in Hok; destruct Hok as [Hp Hrest].
      destruct s as [sl [sr []]]; destruct Hh as [Hl Hr].
      cbn [tryEnqFUs map fusTree evalActionPropGen] in H.
      destruct (evalExpr (fuAccepts F xlen narrow (fuL p) type pkt)) eqn:Hacc.
      + rewrite evalActionPropGen_liftAction_child0Path in H.
        destruct (lo_canEnq _ _ _ _ _ _ Hp _ _ _ H) as [b [H1 Hb]].
        cbn [evalActionPropGen] in H1.
        destruct (andb go b) eqn:Hgb; cbn [evalExpr fold_left map evalAndBinary evalBinary KindCustomInd InvDefault andb] in H1;
          rewrite Hgb in H1; cbn [evalActionPropGen] in H1.
        * apply andb_true_iff in Hgb; destruct Hgb as [-> ->].
          rewrite evalActionPropGen_liftAction_child0Path in H1.
          destruct (lo_enq _ _ _ _ _ _ Hp _ _ _ _ _ Hl (Hb eq_refl) ltac:(rewrite Hpkt; exact Hacc) H1) as [sl' [H2 Hl']].
          cbn [evalActionPropGen] in H2.
          eexists _, true; split; [exact H2 | split; [discriminate |]]; intros _; split; [reflexivity |].
          exists 0%nat; split; [cbn [route]; unfold acceptsF; rewrite Hacc; reflexivity |].
          cbn [FUsHold Fst Snd]; split; [exact Hl' |].
          apply (FUsHold_ext _ _ (fun i => f (S i))); [intros i; reflexivity | exact Hr].
        * eexists _, false; split; [exact H1 | split; [reflexivity | discriminate]].
      + rewrite evalActionPropGen_liftAction_child1Path in H.
        destruct (IH _ _ (fun i => f (S i)) go pkt inp _ Hrest Hr Hpkt H) as [sr' [b [H1 [Hf Ht]]]].
        cbn [evalActionPropGen] in H1.
        eexists _, b; split; [exact H1 | split].
        * intros Hb; rewrite (Hf Hb); reflexivity.
        * intros Hb; destruct (Ht Hb) as [Hgo [i [Hi Hs]]]; split; [exact Hgo |].
          exists (S i); split; [cbn [route]; unfold acceptsF; rewrite Hacc, Hi; reflexivity |].
          cbn [FUsHold Fst Snd]; split; [exact Hl |].
          apply (FUsHold_ext _ _ _ _ (fun j => eq_refl) Hs).
  Qed.

  Local Abbreviation OutK := (FUOutK F xlen).
  Local Abbreviation ResK := (FpuResK F xlen).

  Lemma evalExpr_And2 : forall (a b : Expr type Bool), evalExpr (And [a; b]) = andb (evalExpr a) (evalExpr b).
  Proof. intros a b; cbn [evalExpr fold_left map]; destruct (evalExpr a), (evalExpr b); reflexivity. Qed.

  Lemma evalExpr_And3 : forall (a b c : Expr type Bool),
    evalExpr (And [a; b; c]) = andb (andb (evalExpr a) (evalExpr b)) (evalExpr c).
  Proof. intros a b c; cbn [evalExpr fold_left map]; destruct (evalExpr a), (evalExpr b), (evalExpr c); reflexivity. Qed.

  Lemma evalExpr_OrB2 : forall (a b : Expr type Bool), evalExpr (Or [a; b]) = orb (evalExpr a) (evalExpr b).
  Proof. intros a b; cbn [evalExpr fold_left map evalOrBinary evalBinary KindCustomInd getDefault]; reflexivity. Qed.

  Lemma evalExpr_And2_Not : forall (a b : Expr type Bool),
    evalExpr (And [ a ; Not b ]) = andb (evalExpr a) (negb (evalExpr b)).
  Proof. intros a b; cbn [evalExpr fold_left map]; destruct (evalExpr a), (evalExpr b); reflexivity. Qed.

  (* ---------------------------------------------------------------------------
   * FU rules, through lenses
   * --------------------------------------------------------------------------- *)

  Variable lpsAll : list FUP.
  Local Abbreviation lsAll := (map fuL lpsAll).
  Local Abbreviation IT := (implTree F xlen narrow nint lsAll).
  Local Abbreviation St := (TreeState ElemState IT).

  (* The effect of a write-back of the fu output `o` (an `Option`) on the arch and control state. *)
  Definition wbUpdO (S : St) (o : type (Option OutK)) : St :=
    let A := S.(Fst) in
    let C := S.(Snd).(Fst) in
    let A1 := archSetFpr flen A (evalExpr ((#o)`"data"`"rd")) (evalExpr ((#o)`"data"`"res"`"res")) in
    let A2 := archSetFflags flen A1 (evalExpr (Or [ Var type (Bit 5) (archFflags flen A1) ; (#o)`"data"`"res"`"flags" ])) in
    let C1 := mkCtl (evalExpr (bitClrE type (Var type (Bit RegVecSz) C.(Fst)) ((#o)`"data"`"rd"))) C.(Snd).(Fst) C.(Snd).(Snd).(Fst) in
    (A2 ,, (C1 ,, S.(Snd).(Snd))).

  Record LensFwd {T : Tree Elem} (lf : forall k, Action type T k -> Action type IT k)
    (get : St -> TreeState ElemState T) (set : St -> TreeState ElemState T -> St) : Prop := {
    lens_ev : forall env k (a : Action type T k) S Q,
      evalActionPropGen env (lf k a) S Q ->
      exists env', evalActionPropGen env' a (get S) (fun t r => Q (set S t) r) ;
    lens_get_set : forall S t, get (set S t) = t ;
    lens_set_get : forall S, set S (get S) = S ;
    lens_get_wb : forall S o, get (wbUpdO S o) = get S
  }.

  Lemma lens_child0 : forall (L : FU F xlen narrow) (ls : list (FU F xlen narrow)) lf get set,
    @LensFwd (fusTree F xlen narrow (L :: ls)) lf get set ->
    @LensFwd (fuTree F xlen narrow L) (fun k a => lf k (liftAction child0Path a))
      (fun S => (get S).(Fst)) (fun S t => set S (t ,, (get S).(Snd))).
  Proof.
    intros L ls lf get set [Hev Hgs Hsg Hgw]; constructor.
    - intros env k a S Q H; destruct (Hev _ _ _ _ _ H) as [env' H1].
      cbn [fusTree] in *; destruct (get S) as [tl tr] eqn:Hg.
      rewrite evalActionPropGen_liftAction_child0Path in H1; eexists; exact H1.
    - intros S t; rewrite Hgs; reflexivity.
    - intros S; cbn [fusTree] in *.
      cbv beta; transitivity (set S (get S)); [| apply Hsg].
      f_equal; destruct (get S); reflexivity.
    - intros S o; rewrite Hgw; reflexivity.
  Qed.

  Lemma lens_child1 : forall (L : FU F xlen narrow) (ls : list (FU F xlen narrow)) lf get set,
    @LensFwd (fusTree F xlen narrow (L :: ls)) lf get set ->
    @LensFwd (fusTree F xlen narrow ls) (fun k a => lf k (liftAction child1Path a))
      (fun S => (get S).(Snd).(Fst)) (fun S t => set S ((get S).(Fst) ,, (t ,, tt))).
  Proof.
    intros L ls lf get set [Hev Hgs Hsg Hgw]; constructor.
    - intros env k a S Q H; destruct (Hev _ _ _ _ _ H) as [env' H1].
      cbn [fusTree] in *; destruct (get S) as [tl [tr []]] eqn:Hg.
      rewrite evalActionPropGen_liftAction_child1Path in H1; eexists; exact H1.
    - intros S t; rewrite Hgs; reflexivity.
    - intros S; cbn [fusTree] in *.
      cbv beta; transitivity (set S (get S)); [| apply Hsg].
      f_equal; destruct (get S) as [a [b []]]; reflexivity.
    - intros S o; rewrite Hgw; reflexivity.
  Qed.

  Lemma lens_fus :
    @LensFwd (fusTree F xlen narrow lsAll) (fun k a => liftFUs F xlen narrow nint lsAll type a)
      (fun S => S.(Snd).(Snd).(Fst)) (fun S t => (S.(Fst) ,, (S.(Snd).(Fst) ,, (t ,, tt)))).
  Proof.
    constructor.
    - intros env k a [A [C [Ls []]]] Q H; exact (ev_liftFUs _ _ _ _ _ a env A C Ls Q H).
    - reflexivity.
    - intros [A [C [Ls []]]]; reflexivity.
    - reflexivity.
  Qed.

  Lemma Retv_zero : forall (Q : St -> type (Bit 0) -> Prop) S (z : type (Bit 0)), Q S z -> Q S Zmod.zero.
  Proof. intros Q S z H; rewrite (bits0_eq Zmod.zero z); exact H. Qed.

  Lemma wbRule_fwd : forall L V (Hok : FUOk F xlen wlen narrow L V) lf get set (Hl : LensFwd lf get set)
    env S xs Q,
    lvHolds F xlen narrow L V (get S) xs ->
    evalActionPropGen env (wbRule F xlen narrow nint lsAll type L lf) S Q ->
    exists S', Q S' Zmod.zero /\
      (S' = S \/
       exists (o : type (Option OutK)) x rest t', xs = x :: rest /\ o @% "data" = fuSpec F xlen wlen narrow x /\
         (fuSpec F xlen wlen narrow x) @% "res" @% "writesF" = true /\
         lvHolds F xlen narrow L V t' rest /\ S' = set (wbUpdO S o) t').
  Proof.
    intros L V Hok lf get set Hl env S xs Q Hh H.
    unfold wbRule in H; apply ev_LetAction in H.
    destruct (lens_ev _ _ _ Hl _ _ _ _ _ H) as [env1 H0].
    destruct (lo_first _ _ _ _ _ _ Hok _ _ _ _ Hh H0) as [o [H1 Ho]].
    rewrite (lens_set_get _ _ _ Hl) in H1; cbv beta in H1; apply ev_IfElse_fwd in H1.
    destruct H1 as [[Hc H1] | [Hc H1]].
    - rewrite evalExpr_And2 in Hc.
      change (andb (o @% "valid") (o @% "data" @% "res" @% "writesF") = true) in Hc.
      apply andb_true_iff in Hc; destruct Hc as [Hv Hw].
      destruct (Ho Hv) as [x [xs' [Hx [Hd Hready]]]].
      destruct S as [A [[p [lp [ib []]]] [Ls []]]].
      cbn [evalActionPropGen] in H1.
      change (A ,, ((p ,, (lp ,, (ib ,, tt))) ,, (Ls ,, tt))) with (mkIT F xlen narrow nint lsAll A (mkCtl p lp ib) Ls) in H1.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFpr flen s _ _) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_archWriteFpr flen _ _ s P)) in H1.
      cbn [evalActionPropGen] in H1.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFflags flen s : type (Bit 5)))
                (fun env' s P => evalActionPropGen_archReadFflags flen s P)) in H1.
      cbn [evalActionPropGen] in H1.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFflags flen s _) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_archWriteFflags flen _ s P)) in H1.
      cbn [evalActionPropGen] in H1.
      rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (p : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadPend ISK xlen nint p lp ib P)) in H1.
      cbn [evalActionPropGen] in H1.
      rewrite (ev_liftCtl _ _ _ _ _ _ (fun _ => mkCtl _ lp ib) (fun _ => (Zmod.zero : type (Bit 0))) _ (fun env' P => ev_ctlWritePend ISK xlen nint p lp ib _ P)) in H1.
      cbn [evalActionPropGen] in H1.
      destruct (lens_ev _ _ _ Hl _ _ _ _ _ H1) as [env2 H2].
      set (S0 := mkIT F xlen narrow nint lsAll A (mkCtl p lp ib) Ls) in *.
      match type of H2 with evalActionPropGen _ _ (get ?S1) _ =>
        assert (Hg : get S1 = get S0) by (rewrite <- (lens_get_wb _ _ _ Hl S0 o); reflexivity);
        rewrite Hg in H2 end.
      unfold S0 in H2 |- *; rewrite Hx in Hh.
      destruct (lo_deq _ _ _ _ _ _ Hok _ _ _ _ _ Hh Hready H2) as [t' [H3 Ht']].
      cbn [evalActionPropGen] in H3.
      eexists; split; [eapply Retv_zero; exact H3 |].
      right; exists o, x, xs', t'; split; [exact Hx | split; [exact Hd | split; [rewrite <- Hd; exact Hw | split; [exact Ht' |]]]].
      reflexivity.
    - cbn [evalActionPropGen] in H1.
      eexists; split; [eapply Retv_zero; exact H1 | left; reflexivity].
  Qed.

  (* Every rule of the fus is a fu-internal step or a write-back of the head of one fu. *)
  Lemma fusRules_fwd : forall lps lf get set,
    @LensFwd (fusTree F xlen narrow (map fuL lps)) lf get set -> Forall FUOkP lps ->
    forall env r X g Q,
      FUsHold lps (get X) g ->
      In r (fusRules F xlen narrow type IT (wbRule F xlen narrow nint lsAll type) (map fuL lps) lf) ->
      evalActionPropGen env r X Q ->
      exists S', Q S' Zmod.zero /\
        ((exists t', S' = set X t' /\ FUsHold lps t' g) \/
         (exists (o : type (Option OutK)) i x rest t', g i = x :: rest /\
            o @% "data" = fuSpec F xlen wlen narrow x /\
            (fuSpec F xlen wlen narrow x) @% "res" @% "writesF" = true /\
            S' = set (wbUpdO X o) t' /\ FUsHold lps t' (setAt g i rest))).
  Proof.
    induction lps as [| p rest IH]; intros lf get set Hl Hok env r X g Q Hh Hin H; [destruct Hin |].
    apply Forall_cons_iff in Hok; destruct Hok as [Hp Hrest].
    pose proof (lens_child0 _ _ _ _ _ Hl) as Hl0.
    pose proof (lens_child1 _ _ _ _ _ Hl) as Hl1.
    cbn [FUsHold] in Hh; destruct Hh as [H0 H1].
    cbn [map fusRules] in Hin; destruct Hin as [<- | Hin].
    - (* write-back of fu 0 *)
      destruct (wbRule_fwd _ _ Hp _ _ _ Hl0 env X (g 0%nat) Q H0 H) as [S' [HQ [-> | [o [x [xs [t' [Hx [Hd [Hw [Ht ->]]]]]]]]]]].
      + exists X; split; [exact HQ |]; left; exists (get X); split; [symmetry; apply (lens_set_get _ _ _ Hl) |].
        split; [exact H0 | exact H1].
      + eexists; split; [exact HQ |]; right.
        exists o, 0%nat, x, xs, (t' ,, (get X).(Snd)); split; [exact Hx | split; [exact Hd | split; [exact Hw | split]]].
        * cbv beta; rewrite (lens_get_wb _ _ _ Hl); reflexivity.
        * cbn [FUsHold Fst Snd]; split; [exact Ht |].
          apply (FUsHold_ext _ _ (fun i => g (S i))); [intros i; reflexivity | exact H1].
    - apply in_app_or in Hin; destruct Hin as [Hin | Hin].
      + (* fu-internal rule of fu 0 *)
        apply in_map_iff in Hin; destruct Hin as [r' [<- Hin]].
        destruct (lens_ev _ _ _ Hl0 _ _ _ _ _ H) as [env' H'].
        destruct (lo_rules _ _ _ _ _ _ Hp _ _ _ _ _ Hin H0 H') as [t' [HQ Ht]].
        eexists; split; [exact HQ |]; left.
        exists (t' ,, (get X).(Snd)); split; [reflexivity |].
        cbn [FUsHold Fst Snd]; split; [exact Ht | exact H1].
      + (* a rule of the other fus *)
        destruct (IH _ _ _ Hl1 Hrest env r X (fun i => g (S i)) Q H1 Hin H)
          as [S' [HQ [[t' [-> Ht]] | [o [i [x [xs [t' [Hx [Hd [Hw [-> Ht]]]]]]]]]]]].
        * eexists; split; [exact HQ |]; left.
          exists ((get X).(Fst) ,, (t' ,, tt)); split; [reflexivity |].
          cbn [FUsHold Fst Snd]; split; [exact H0 | exact Ht].
        * eexists; split; [exact HQ |]; right.
          exists o, (S i), x, xs, ((get X).(Fst) ,, (t' ,, tt)); split; [exact Hx | split; [exact Hd | split; [exact Hw | split]]].
          -- cbv beta; rewrite (lens_get_wb _ _ _ Hl); reflexivity.
          -- cbn [FUsHold Fst Snd]; split; [exact H0 |].
             apply (FUsHold_ext _ _ _ _ (fun j => eq_refl) Ht).
  Qed.

  Lemma implRules_fwd : Forall FUOkP lpsAll ->
    forall env r (X : St) g Q,
      FUsHold lpsAll X.(Snd).(Snd).(Fst) g ->
      In r (tl (fpuImplRules F xlen wlen narrow nint lsAll type)) ->
      evalActionPropGen env r X Q ->
      exists S', Q S' Zmod.zero /\
        ((exists t', S' = (X.(Fst) ,, (X.(Snd).(Fst) ,, (t' ,, tt))) /\ FUsHold lpsAll t' g) \/
         (exists (o : type (Option OutK)) i x rest t', g i = x :: rest /\
            o @% "data" = fuSpec F xlen wlen narrow x /\
            (fuSpec F xlen wlen narrow x) @% "res" @% "writesF" = true /\
            S' = ((wbUpdO X o).(Fst) ,, ((wbUpdO X o).(Snd).(Fst) ,, (t' ,, tt))) /\
            FUsHold lpsAll t' (setAt g i rest))).
  Proof.
    intros Hok env r X g Q Hh Hin H.
    exact (fusRules_fwd lpsAll _ _ _ lens_fus Hok env r X g Q Hh Hin H).
  Qed.
End FUs.

(* ===========================================================================
 * 4. INTERFACE ACTIONS
 * =========================================================================== *)

Lemma if_fwd : forall (b : bool) (P Q : Prop), (if b then P else Q) -> (b = true /\ P) \/ (b = false /\ Q).
Proof. intros [|] P Q H; auto. Qed.

Definition busyF (p lp : bits RegVecSz) (r : bits FprIdxSz) : bool := orb (bitOf p r) (bitOf lp r).

Lemma evalExpr_bitTestE' : forall (w : bits RegVecSz) (e : Expr type (Bit FprIdxSz)),
  evalExpr (bitTestE type (Var type (Bit RegVecSz) w) e) = bitOf w (evalExpr e).
Proof. intros w e; exact (evalExpr_bitTestE w (evalExpr e)). Qed.

Lemma evalExpr_busyE : forall (p lp : bits RegVecSz) (e : Expr type (Bit FprIdxSz)),
  evalExpr (busyE type p lp e) = busyF p lp (evalExpr e).
Proof.
  intros p lp e; unfold busyE, busyF; cbn [evalExpr fold_left map evalOrBinary evalBinary KindCustomInd getDefault].
  rewrite !evalExpr_bitTestE'; reflexivity.
Qed.

Definition sbOkF {narrow : list FpFmt} (p lp : bits RegVecSz) (pkt : type (FpuPktK narrow)) (wf : bool) : bool :=
  (if usesRs1 narrow pkt then negb (busyF p lp (pktRs1 pkt)) else true) &&
  (if usesRs2 narrow pkt then negb (busyF p lp (pktRs2 pkt)) else true) &&
  (if usesRs3 narrow pkt then negb (busyF p lp (pktRs3 pkt)) else true) &&
  (if wf then negb (busyF p lp (pktRd pkt)) else true).

Lemma evalExpr_sbOkE : forall narrow p lp pkt wf, evalExpr (sbOkE narrow type p lp pkt wf) = sbOkF p lp pkt wf.
Proof.
  intros narrow p lp pkt wf; unfold sbOkE, sbOkF, usesRs1, usesRs2, usesRs3.
  cbn [evalExpr fold_left map evalNot KindCustomInd].
  rewrite !evalExpr_busyE; destruct wf; reflexivity.
Qed.

Lemma bitOf_set' : forall (w : bits RegVecSz) (e : Expr type (Bit FprIdxSz)) j,
  bitOf (evalExpr (bitSetE type (Var type (Bit RegVecSz) w) e)) j = if Zmod.eqb j (evalExpr e) then true else bitOf w j.
Proof. intros w e j; exact (bitOf_set w (evalExpr e) j). Qed.

Lemma bitOf_clr' : forall (w : bits RegVecSz) (e : Expr type (Bit FprIdxSz)) j,
  bitOf (evalExpr (bitClrE type (Var type (Bit RegVecSz) w) e)) j = if Zmod.eqb j (evalExpr e) then false else bitOf w j.
Proof. intros w e j; exact (bitOf_clr w (evalExpr e) j). Qed.

Section Interface.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Local Abbreviation ISK := (IntStK (fmtW F) narrow).
  Variable nint : nat.
  Variable lps : list (FUP F xlen narrow).

  Local Abbreviation InK := (FUInK F xlen narrow).
  Local Abbreviation ls := (map (fuL F xlen narrow) lps).
  Local Abbreviation IT := (implTree F xlen narrow nint ls).
  Local Abbreviation mkS := (mkIT F xlen narrow nint ls).

  Definition wfOf (pkt : type (FpuPktK narrow)) : bool := negb (opWritesXV narrow (pkt @% "op")).

  (* The fu input built at issue. *)
  Definition inpOf (A : ArchSt flen) (pkt : type (FpuPktK narrow)) (x : bits xlen) : type InK :=
    (pkt ,, (rmOf pkt (archFrm flen A) ,, (archFpr flen A (pktRs1 pkt) ,, (archFpr flen A (pktRs2 pkt) ,,
     (archFpr flen A (pktRs3 pkt) ,, (x ,, tt)))))).

  Definition bitSetV (w : bits RegVecSz) (r : bits FprIdxSz) : bits RegVecSz :=
    evalExpr (bitSetE type (Var type (Bit RegVecSz) w) (Var type (Bit FprIdxSz) r)).
  Definition bitClrV (w : bits RegVecSz) (r : bits FprIdxSz) : bits RegVecSz :=
    evalExpr (bitClrE type (Var type (Bit RegVecSz) w) (Var type (Bit FprIdxSz) r)).

  (* Conversion never needs to look inside the integer-result function. *)
  Local Strategy opaque [intOutOf].

  (* The integer result of an input, as the impl computes it at issue. *)
  Definition intEntOf (x : type InK) : type (IntEntK xlen) :=
    (pktRd (x @% "pkt") ,, ((evalLetExpr (intOutOf F xlen wlen narrow type x)) @% "xres" ,, tt)).
  Definition intFlagsOf (x : type InK) : bits 5 := (evalLetExpr (intOutOf F xlen wlen narrow type x)) @% "flags".

  (* What is latched for an integer-result operation with input `x`. *)
  Definition stOf (x : type InK) : type ISK :=
    (pktRd (x @% "pkt") ,, (x @% "pkt" @% "op" ,, (x @% "rm" ,, (x @% "a" ,, (x @% "b" ,, tt))))).

  Lemma fpuIssue_fwd : forall (env : Env IT) A p lp iq Ls pkt x Q f q s,
    Forall (FUOkP F xlen wlen narrow) lps -> FUsHold F xlen narrow lps Ls f -> IntqHolds ISK xlen nint iq q s ->
    evalActionPropGen env (fpuIssue F xlen narrow nint ls type pkt x) (mkS A (mkCtl p lp iq) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\
      (ok = false -> S' = mkS A (mkCtl p lp iq) Ls) /\
      (ok = true -> sbOkF p lp pkt (wfOf pkt) = true /\
         ((wfOf pkt = true /\ exists i Ls', route F xlen narrow lps pkt = Some i /\
             FUsHold F xlen narrow lps Ls' (setAt F xlen narrow f i (f i ++ [inpOf A pkt x])) /\
             S' = mkS (archSetFs flen A dirtyZ) (mkCtl (bitSetV p (pktRd pkt)) lp iq) Ls') \/
          (wfOf pkt = false /\ exists iq', IntqHolds ISK xlen nint iq' q (s ++ [stOf (inpOf A pkt x)]) /\
             S' = mkS (archSetFs flen A dirtyZ) (mkCtl p lp iq') Ls))).
  Proof.
    intros env A p lp iq Ls pkt x Q f q s Hok Hh Hq H.
    unfold fpuIssue in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (p : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadPend ISK xlen nint p lp iq P)) in H.
    cbn beta in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (lp : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadLpend ISK xlen nint p lp iq P)) in H.
    cbn beta in H.
    rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFrm flen s : type (Bit 3)))
              (fun env' s P => evalActionPropGen_archReadFrm flen s P)) in H.
    cbn beta in H.
    do 3 (rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFpr flen s (evalExpr (_ : Expr type (Bit FprIdxSz))) : type (Bit flen)))
              (fun env' s P => evalActionPropGen_archReadFpr flen _ s P)) in H; cbn beta in H).
    apply ev_liftFUs in H; destruct H as [env1 H].
    destruct (tryEnqFUs_fwd F xlen wlen narrow lps env1 Ls f _ pkt (inpOf A pkt x) _ Hok Hh eq_refl H)
      as [Ls' [b [H1 [Hf Ht]]]].
    cbv beta in H1.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (stageCanEnqV ISK s : type Bool)) _ (fun env' P => ev_stageCanEnq ISK xlen nint p lp iq q s Hq P)) in H1.
    cbn beta in H1; cbn [evalActionPropGen] in H1.
    set (sb := sbOkF p lp pkt (wfOf pkt)) in *.
    destruct b.
    - (* enqueued into a fu: an f result *)
      destruct (Ht eq_refl) as [Hgo' [i [Hi Hl']]].
      rewrite evalExpr_And2, !evalExpr_Var, evalExpr_sbOkE in Hgo'.
      change (sb && wfOf pkt = true) in Hgo'.
      apply andb_true_iff in Hgo'; destruct Hgo' as [Hsb Hw].
      apply if_fwd in H1; destruct H1 as [[_ H1] | [Hc _]]; [| discriminate Hc].
      cbn [evalActionPropGen] in H1.
      rewrite (ev_liftCtl _ _ _ _ _ _ (fun _ => mkCtl _ lp iq) (fun _ => (Zmod.zero : type (Bit 0))) _ (fun env' P => ev_ctlWritePend ISK xlen nint p lp iq _ P)) in H1.
      cbn beta in H1; cbn [evalActionPropGen] in H1.
      apply if_fwd in H1; destruct H1 as [[Hc _] | [_ H1]].
      { exfalso; rewrite evalExpr_Var, evalExpr_And3, !evalExpr_Var, evalExpr_sbOkE in Hc.
        change (sb && negb (wfOf pkt) && stageCanEnqV ISK s = true) in Hc.
        rewrite Hw, andb_false_r in Hc; discriminate Hc. }
      cbn [evalActionPropGen] in H1.
      apply if_fwd in H1; destruct H1 as [[_ H1] | [Hc _]]; [| discriminate Hc].
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFs flen s _) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_archWriteFs flen _ s P)) in H1.
      cbn [evalActionPropGen] in H1.
      eexists _, true; split; [exact H1 | split; [discriminate |]]; intros _.
      split; [exact Hsb |]; left; split; [exact Hw |].
      exists i, Ls'; split; [exact Hi | split; [exact Hl' | reflexivity]].
    - (* not enqueued into a fu *)
      rewrite (Hf eq_refl) in H1.
      apply if_fwd in H1; destruct H1 as [[Hc _] | [_ H1]]; [discriminate Hc |].
      cbn [evalActionPropGen] in H1.
      apply if_fwd in H1; destruct H1 as [[Hc H1] | [Hc H1]].
      + (* an integer result *)
        rewrite evalExpr_Var, evalExpr_And3, !evalExpr_Var, evalExpr_sbOkE in Hc.
        change (sb && negb (wfOf pkt) && stageCanEnqV ISK s = true) in Hc.
        apply andb_true_iff in Hc; destruct Hc as [Hc Hce]; apply andb_true_iff in Hc; destruct Hc as [Hsb Hw].
        apply negb_true_iff in Hw.
        cbn [evalActionPropGen] in H1.
        apply ev_liftCtl_fwd in H1; destruct H1 as [env2 H1].
        destruct (stageEnq_fwd ISK xlen nint p lp iq q s _ _ Hq Hce H1) as [iq' [H2 Hq']].
        cbn beta in H2; cbn [evalActionPropGen] in H2.
        apply if_fwd in H2; destruct H2 as [[_ H2] | [Hc _]].
        2:{ exfalso; rewrite evalExpr_Var, evalExpr_OrB2, !evalExpr_Var, evalExpr_And3, !evalExpr_Var, evalExpr_sbOkE in Hc.
            change (false || (sb && negb (wfOf pkt) && stageCanEnqV ISK s) = false) in Hc.
            rewrite Hsb, Hw, Hce in Hc; discriminate Hc. }
        rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFs flen s _) (fun _ => (Zmod.zero : type (Bit 0)))
                  (fun env' s P => evalActionPropGen_archWriteFs flen _ s P)) in H2.
        cbn [evalActionPropGen] in H2.
        match type of H2 with Q _ ?v => assert (Hv : v = true) end.
        { rewrite !evalExpr_Var, evalExpr_OrB2, !evalExpr_Var, evalExpr_And3, !evalExpr_Var, evalExpr_sbOkE.
          change (false || (sb && negb (wfOf pkt) && stageCanEnqV ISK s) = true).
          rewrite Hsb, Hw, Hce; reflexivity. }
        rewrite Hv in H2.
        eexists _, true; split; [exact H2 | split; [discriminate |]]; intros _.
        split; [exact Hsb |]; right; split; [exact Hw |].
        exists iq'; split; [exact Hq' | reflexivity].
      + cbn [evalActionPropGen] in H1.
        apply if_fwd in H1; destruct H1 as [[Hc' _] | [_ H1]].
        { exfalso; rewrite evalExpr_Var in Hc; rewrite evalExpr_Var, evalExpr_OrB2, !evalExpr_Var, Hc in Hc'; discriminate Hc'. }
        cbn [evalActionPropGen] in H1.
        match type of H1 with Q _ ?v => assert (Hv : v = false) end.
        { rewrite evalExpr_Var in Hc; rewrite !evalExpr_Var, evalExpr_OrB2, !evalExpr_Var, Hc; reflexivity. }
        rewrite Hv in H1.
        eexists _, false; split; [exact H1 | split; [reflexivity | discriminate]].
  Qed.

  Lemma fpuIntResp_fwd : forall (env : Env IT) A p lp iq Ls Q q s,
    IntqHolds ISK xlen nint iq q s ->
    evalActionPropGen env (fpuIntResp F xlen narrow nint ls type) (mkS A (mkCtl p lp iq) Ls) Q ->
    exists S' (r : type (Option (IntEntK xlen))), Q S' r /\
      (r @% "valid" = false -> S' = mkS A (mkCtl p lp iq) Ls) /\
      (r @% "valid" = true -> exists rest iq', q = (r @% "data") :: rest /\ IntqHolds ISK xlen nint iq' rest s /\
         S' = mkS A (mkCtl p lp iq') Ls).
  Proof.
    intros env A p lp iq Ls Q q s Hq H.
    unfold fpuIntResp in H; cbn [evalActionPropGen] in H.
    apply ev_liftCtl_fwd in H; destruct H as [env1 H].
    destruct (intqFirst_fwd ISK xlen nint p lp iq q s _ Hq H) as [o [H1 Ho]].
    cbv beta in H1; apply if_fwd in H1; destruct H1 as [[Hv H1] | [Hv H1]].
    - change (o @% "valid" = true) in Hv.
      destruct (Ho Hv) as [x [rest [-> Hd]]].
      apply ev_liftCtl_fwd in H1; destruct H1 as [env2 H1].
      destruct (intqDeq_fwd ISK xlen nint p lp iq x rest s _ Hq H1) as [iq' [H2 Hq']].
      cbn [evalActionPropGen] in H2.
      eexists _, o; split; [exact H2 |]; split; [intros Hc; rewrite Hv in Hc; discriminate |]; intros _.
      exists rest, iq'; split; [rewrite Hd; reflexivity | split; [exact Hq' | reflexivity]].
    - change (o @% "valid" = false) in Hv.
      cbn [evalActionPropGen] in H1.
      eexists _, o; split; [exact H1 | split; [reflexivity | intros Hc; rewrite Hv in Hc; discriminate]].
  Qed.

  Lemma fpuReserve_fwd : forall (env : Env IT) A p lp ib Ls rd Q,
    evalActionPropGen env (fpuReserve F xlen narrow nint ls type rd) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\ ok = negb (busyF p lp rd) /\
      S' = (if ok then mkS (archSetFs flen A dirtyZ) (mkCtl p (bitSetV lp rd) ib) Ls else mkS A (mkCtl p lp ib) Ls).
  Proof.
    intros env A p lp ib Ls rd Q H.
    unfold fpuReserve in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (p : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadPend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (lp : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadLpend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    apply if_fwd in H; destruct H as [[Hc H] | [Hc H]].
    - cbn [evalActionPropGen] in H.
      rewrite (ev_liftCtl _ _ _ _ _ _ (fun _ => mkCtl p _ ib) (fun _ => (Zmod.zero : type (Bit 0))) _ (fun env' P => ev_ctlWriteLpend ISK xlen nint p lp ib _ P)) in H.
      cbn beta in H.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFs flen s _) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_archWriteFs flen _ s P)) in H.
      cbn [evalActionPropGen] in H.
      cbn [evalExpr evalNot KindCustomInd] in Hc; rewrite evalExpr_busyE in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr evalNot KindCustomInd]; rewrite evalExpr_busyE; [reflexivity | rewrite Hc; reflexivity].
    - cbn [evalActionPropGen] in H.
      cbn [evalExpr evalNot KindCustomInd] in Hc; rewrite evalExpr_busyE in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr evalNot KindCustomInd]; rewrite evalExpr_busyE; [reflexivity | rewrite Hc; reflexivity].
  Qed.

  Lemma fpuFill_fwd : forall (env : Env IT) A p lp ib Ls rd v Q,
    evalActionPropGen env (fpuFill F xlen narrow nint ls type rd v) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\ ok = bitOf lp rd /\
      S' = (if ok then mkS (archSetFpr flen A rd v) (mkCtl p (bitClrV lp rd) ib) Ls else mkS A (mkCtl p lp ib) Ls).
  Proof.
    intros env A p lp ib Ls rd v Q H.
    unfold fpuFill in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (lp : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadLpend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    apply if_fwd in H; destruct H as [[Hc H] | [Hc H]].
    - cbn [evalActionPropGen] in H.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFpr flen s _ _) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_archWriteFpr flen _ _ s P)) in H.
      cbn beta in H.
      rewrite (ev_liftCtl _ _ _ _ _ _ (fun _ => mkCtl p _ ib) (fun _ => (Zmod.zero : type (Bit 0))) _ (fun env' P => ev_ctlWriteLpend ISK xlen nint p lp ib _ P)) in H.
      cbn [evalActionPropGen] in H.
      cbn [evalExpr] in Hc; rewrite evalExpr_bitTestE' in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr]; rewrite evalExpr_bitTestE'; [reflexivity | rewrite Hc; reflexivity].
    - cbn [evalActionPropGen] in H.
      cbn [evalExpr] in Hc; rewrite evalExpr_bitTestE' in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr]; rewrite evalExpr_bitTestE'; [reflexivity | rewrite Hc; reflexivity].
  Qed.

  Lemma fpuCancel_fwd : forall (env : Env IT) A p lp ib Ls rd Q,
    evalActionPropGen env (fpuCancel F xlen narrow nint ls type rd) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\ ok = bitOf lp rd /\
      S' = (if ok then mkS A (mkCtl p (bitClrV lp rd) ib) Ls else mkS A (mkCtl p lp ib) Ls).
  Proof.
    intros env A p lp ib Ls rd Q H.
    unfold fpuCancel in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (lp : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadLpend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    apply if_fwd in H; destruct H as [[Hc H] | [Hc H]].
    - cbn [evalActionPropGen] in H.
      rewrite (ev_liftCtl _ _ _ _ _ _ (fun _ => mkCtl p _ ib) (fun _ => (Zmod.zero : type (Bit 0))) _ (fun env' P => ev_ctlWriteLpend ISK xlen nint p lp ib _ P)) in H.
      cbn [evalActionPropGen] in H.
      cbn [evalExpr] in Hc; rewrite evalExpr_bitTestE' in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr]; rewrite evalExpr_bitTestE'; [reflexivity | rewrite Hc; reflexivity].
    - cbn [evalActionPropGen] in H.
      cbn [evalExpr] in Hc; rewrite evalExpr_bitTestE' in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr]; rewrite evalExpr_bitTestE'; [reflexivity | rewrite Hc; reflexivity].
  Qed.

  Lemma fpuReadT_fwd : forall (env : Env IT) A p lp ib Ls idx Q,
    evalActionPropGen env (fpuReadT F xlen narrow nint ls type idx) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists r : type (Option (Bit flen)), Q (mkS A (mkCtl p lp ib) Ls) r /\
      r @% "data" = archFpr flen A idx /\ r @% "valid" = negb (busyF p lp idx).
  Proof.
    intros env A p lp ib Ls idx Q H.
    unfold fpuReadT in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (p : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadPend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (lp : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadLpend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFpr flen s idx : type (Bit flen)))
              (fun env' s P => evalActionPropGen_fpuRead F (Var type (Bit FprIdxSz) idx) s P)) in H.
    cbn [evalActionPropGen] in H.
    eexists; split; [exact H | split; [reflexivity |]].
    change (negb (evalExpr (busyE type p lp (Var type (Bit FprIdxSz) idx))) = negb (busyF p lp idx)).
    rewrite evalExpr_busyE; reflexivity.
  Qed.

  Lemma fpuWriteT_fwd : forall (env : Env IT) A p lp ib Ls idx v Q,
    evalActionPropGen env (fpuWriteT F xlen narrow nint ls type idx v) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\ ok = negb (busyF p lp idx) /\
      S' = (if ok then mkS (writeSem F A idx v) (mkCtl p lp ib) Ls else mkS A (mkCtl p lp ib) Ls).
  Proof.
    intros env A p lp ib Ls idx v Q H.
    unfold fpuWriteT in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (p : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadPend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (lp : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadLpend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    apply if_fwd in H; destruct H as [[Hc H] | [Hc H]].
    - rewrite (ev_liftArch _ _ _ _ _ _ (fun s => writeSem F s idx v) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_fpuWrite F (Var type _ idx) (Var type _ v) s P)) in H.
      cbn [evalActionPropGen] in H.
      cbn [evalExpr evalNot KindCustomInd] in Hc; rewrite evalExpr_busyE in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr evalNot KindCustomInd]; rewrite evalExpr_busyE; [reflexivity | rewrite Hc; reflexivity].
    - cbn [evalActionPropGen] in H.
      cbn [evalExpr evalNot KindCustomInd] in Hc; rewrite evalExpr_busyE in Hc.
      eexists _, _; split; [exact H |].
      split; cbn [evalExpr evalNot KindCustomInd]; rewrite evalExpr_busyE; [reflexivity | rewrite Hc; reflexivity].
  Qed.

  Definition drainedF (p : bits RegVecSz) : bool := Zmod.eqb p (Zmod.of_Z (2 ^ RegVecSz) 0).

  (* Drained: no f-result operation in flight and nothing latched. *)
  Definition drainedS (p : bits RegVecSz) (s : list (type ISK)) : bool := drainedF p && stageEmptyV ISK s.

  Lemma fpuDrained_fwd : forall (env : Env IT) A p lp ib Ls Q q s,
    IntqHolds ISK xlen nint ib q s ->
    evalActionPropGen env (fpuDrained F xlen narrow nint ls type) (mkS A (mkCtl p lp ib) Ls) Q ->
    Q (mkS A (mkCtl p lp ib) Ls) (drainedS p s).
  Proof.
    intros env A p lp ib Ls Q q s Hq H.
    unfold fpuDrained in H; cbn [evalActionPropGen] in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (p : type (Bit RegVecSz))) _ (fun env' P => ev_ctlReadPend ISK xlen nint p lp ib P)) in H.
    cbn beta in H.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (stageEmptyV ISK s : type Bool)) _ (fun env' P => ev_stageEmpty ISK xlen nint p lp ib q s Hq P)) in H.
    cbn [evalActionPropGen] in H.
    rewrite evalExpr_And2 in H; exact H.
  Qed.

  Lemma fpuFflagsWriteT_fwd : forall (env : Env IT) A p lp ib Ls v Q q s,
    IntqHolds ISK xlen nint ib q s ->
    evalActionPropGen env (fpuFflagsWriteT F xlen narrow nint ls type v) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\ ok = drainedS p s /\
      S' = (if ok then mkS (fflagsWriteSem F A v) (mkCtl p lp ib) Ls else mkS A (mkCtl p lp ib) Ls).
  Proof.
    intros env A p lp ib Ls v Q q s Hq H.
    unfold fpuFflagsWriteT in H; cbn [evalActionPropGen] in H.
    apply (fpuDrained_fwd _ _ _ _ _ _ _ q s Hq) in H; cbv beta in H.
    destruct (drainedS p s) eqn:Hd; cbn [evalExpr evalActionPropGen] in H.
    - rewrite (ev_liftArch _ _ _ _ _ _ (fun s => fflagsWriteSem F s v) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_fflagsWrite F (Var type _ v) s P)) in H.
      cbn [evalActionPropGen] in H.
      eexists _, true; split; [exact H | split; reflexivity].
    - eexists _, false; split; [exact H | split; reflexivity].
  Qed.

  Lemma fpuFcsrWriteT_fwd : forall (env : Env IT) A p lp ib Ls v Q q s,
    IntqHolds ISK xlen nint ib q s ->
    evalActionPropGen env (fpuFcsrWriteT F xlen narrow nint ls type v) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S' (ok : bool), Q S' ok /\ ok = drainedS p s /\
      S' = (if ok then mkS (fcsrWriteSem F A v) (mkCtl p lp ib) Ls else mkS A (mkCtl p lp ib) Ls).
  Proof.
    intros env A p lp ib Ls v Q q s Hq H.
    unfold fpuFcsrWriteT in H; cbn [evalActionPropGen] in H.
    apply (fpuDrained_fwd _ _ _ _ _ _ _ q s Hq) in H; cbv beta in H.
    destruct (drainedS p s) eqn:Hd; cbn [evalExpr evalActionPropGen] in H.
    - rewrite (ev_liftArch _ _ _ _ _ _ (fun s => fcsrWriteSem F s v) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_fcsrWrite F (Var type _ v) s P)) in H.
      cbn [evalActionPropGen] in H.
      eexists _, true; split; [exact H | split; reflexivity].
    - eexists _, false; split; [exact H | split; reflexivity].
  Qed.

  Lemma fpuFflagsReadT_fwd : forall (env : Env IT) A p lp ib Ls Q q s,
    IntqHolds ISK xlen nint ib q s ->
    evalActionPropGen env (fpuFflagsReadT F xlen narrow nint ls type) (mkS A (mkCtl p lp ib) Ls) Q ->
    Q (mkS A (mkCtl p lp ib) Ls) (archFflags flen A ,, (drainedS p s ,, tt)).
  Proof.
    intros env A p lp ib Ls Q q s Hq H.
    unfold fpuFflagsReadT in H; cbn [evalActionPropGen] in H.
    apply (fpuDrained_fwd _ _ _ _ _ _ _ q s Hq) in H; cbv beta in H.
    rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFflags flen s : type (Bit 5)))
              (fun env' s P => evalActionPropGen_fflagsRead F s P)) in H.
    cbn [evalActionPropGen] in H; exact H.
  Qed.

  Lemma fpuFcsrReadT_fwd : forall (env : Env IT) A p lp ib Ls Q q s,
    IntqHolds ISK xlen nint ib q s ->
    evalActionPropGen env (fpuFcsrReadT F xlen narrow nint ls type) (mkS A (mkCtl p lp ib) Ls) Q ->
    Q (mkS A (mkCtl p lp ib) Ls) (fcsrOf F A ,, (drainedS p s ,, tt)).
  Proof.
    intros env A p lp ib Ls Q q s Hq H.
    unfold fpuFcsrReadT in H; cbn [evalActionPropGen] in H.
    apply (fpuDrained_fwd _ _ _ _ _ _ _ q s Hq) in H; cbv beta in H.
    rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (fcsrOf F s : type (Bit 8)))
              (fun env' s P => evalActionPropGen_fcsrRead F s P)) in H.
    cbn [evalActionPropGen] in H; exact H.
  Qed.

  Lemma ev_fpuFrmRead : forall (env : Env IT) A C Ls Q,
    evalActionPropGen env (fpuFrmRead F xlen narrow nint ls type) (mkS A C Ls) Q <-> Q (mkS A C Ls) (archFrm flen A).
  Proof. intros; apply (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFrm flen s : type (Bit 3))) (fun env' s P => evalActionPropGen_frmRead F s P)). Qed.

  Lemma ev_fpuFrmWrite : forall (env : Env IT) A C Ls v Q,
    evalActionPropGen env (fpuFrmWrite F xlen narrow nint ls type v) (mkS A C Ls) Q <-> Q (mkS (frmWriteSem F A v) C Ls) Zmod.zero.
  Proof. intros; apply (ev_liftArch _ _ _ _ _ _ (fun s => frmWriteSem F s v) (fun _ => (Zmod.zero : type (Bit 0))) (fun env' s P => evalActionPropGen_frmWrite F (Var type _ v) s P)). Qed.

  Lemma ev_fpuFsRead : forall (env : Env IT) A C Ls Q,
    evalActionPropGen env (fpuFsRead F xlen narrow nint ls type) (mkS A C Ls) Q <-> Q (mkS A C Ls) (archFs flen A).
  Proof. intros; apply (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFs flen s : type (Bit 2))) (fun env' s P => evalActionPropGen_fsRead F s P)). Qed.

  Lemma ev_fpuFsWrite : forall (env : Env IT) A C Ls v Q,
    evalActionPropGen env (fpuFsWrite F xlen narrow nint ls type v) (mkS A C Ls) Q <-> Q (mkS (fsWriteSem F A v) C Ls) Zmod.zero.
  Proof. intros; apply (ev_liftArch _ _ _ _ _ _ (fun s => fsWriteSem F s v) (fun _ => (Zmod.zero : type (Bit 0))) (fun env' s P => evalActionPropGen_fsWrite F (Var type _ v) s P)). Qed.

  (* --- The compute rule of the latched integer-result operation --- *)

  Local Strategy opaque [intOutOfT].

  Definition stOut (t : type ISK) : type (IntOutK xlen) :=
    evalLetExpr (intOutOfT F xlen wlen narrow type (t @% "op") (t @% "rm") (t @% "a") (t @% "b")).
  Definition stEnt (t : type ISK) : type (IntEntK xlen) := (t @% "rd" ,, ((stOut t) @% "xres" ,, tt)).
  Definition stFlags (t : type ISK) : bits 5 := (stOut t) @% "flags".

  (* What the rule computes from the latch is what issue would have computed from the input. *)
  Local Strategy opaque [toIntCore toIntCoreH fpUnpack decodeOp].
  Local Strategy transparent [intOutOf intOutOfT].

  (* The conditions under which the one-shifter conversion is the core's
   * (`Proof/ToIntShiftProof.v`). *)
  Definition ToIntCond : Prop :=
    2 <= fmtE F /\ 0 <= fmtF F /\ 0 <= xlen /\ fmtF F + 1 < 2 ^ (fmtE F - 1) /\ xlen + 4 <= 7 * 2 ^ (fmtE F - 1).

  Lemma stOut_stOf : ToIntCond -> forall x : type InK, stOut (stOf x) = evalLetExpr (intOutOf F xlen wlen narrow type x).
  Proof.
    intros [He [Hf [Hx [Hfe Hxe]]]] x; unfold stOut, stOf, intOutOfT, intOutOf, toIntSpec, reqOf; cbn [evalLetExpr].
    rewrite (toIntCoreH_eq (fmtE F) (fmtF F) xlen wlen He Hf Hx Hfe Hxe); reflexivity.
  Qed.

  Local Strategy opaque [intOutOf intOutOfT].

  Lemma stEnt_stOf : ToIntCond -> forall x : type InK, stEnt (stOf x) = intEntOf x.
  Proof. intros Hc x; unfold stEnt, intEntOf; rewrite (stOut_stOf Hc); reflexivity. Qed.

  Lemma stFlags_stOf : ToIntCond -> forall x : type InK, stFlags (stOf x) = intFlagsOf x.
  Proof. intros Hc x; unfold stFlags, intFlagsOf; rewrite (stOut_stOf Hc); reflexivity. Qed.

  Lemma intCompRule_fwd : forall (env : Env IT) A p lp ib Ls Q q s,
    IntqHolds ISK xlen nint ib q s ->
    evalActionPropGen env (intCompRule F xlen wlen narrow nint ls type) (mkS A (mkCtl p lp ib) Ls) Q ->
    exists S', Q S' Zmod.zero /\
      (S' = mkS A (mkCtl p lp ib) Ls \/
       exists t rest ib', s = t :: rest /\ IntqHolds ISK xlen nint ib' (q ++ [stEnt t]) rest /\
         S' = mkS (archSetFflags flen A (Zmod.or (archFflags flen A) (stFlags t))) (mkCtl p lp ib') Ls).
  Proof.
    intros env A p lp ib Ls Q q s Hq H.
    unfold intCompRule in H; cbn [evalActionPropGen] in H.
    apply ev_liftCtl_fwd in H; destruct H as [env1 H].
    destruct (stageFirst_fwd ISK xlen nint p lp ib q s _ Hq H) as [o [H1 Ho]]; cbv beta in H1.
    rewrite (ev_liftCtl _ _ _ _ _ _ (fun c => c) (fun _ => (intqCanEnqV xlen nint q : type Bool)) _ (fun env' P => ev_intqCanEnq ISK xlen nint p lp ib q s Hq P)) in H1.
    cbn beta in H1; cbn [evalActionPropGen] in H1.
    apply if_fwd in H1; destruct H1 as [[Hc H1] | [Hc H1]].
    - rewrite evalExpr_And2, !evalExpr_Var in Hc; apply andb_true_iff in Hc; destruct Hc as [Hv Hce].
      change (o @% "valid" = true) in Hv.
      destruct (Ho Hv) as [t [rest [-> Hd]]].
      rewrite evalActionPropGen_toAction in H1; cbv beta in H1.
      apply ev_liftCtl_fwd in H1; destruct H1 as [env2 H1].
      destruct (intqEnq_fwd ISK xlen nint p lp ib q (t :: rest) _ _ Hq Hce H1) as [ib1 [H2 Hq1]].
      cbn beta in H2.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => s) (fun s => (archFflags flen s : type (Bit 5)))
                (fun env' s P => evalActionPropGen_archReadFflags flen s P)) in H2.
      cbn beta in H2.
      rewrite (ev_liftArch _ _ _ _ _ _ (fun s => archSetFflags flen s _) (fun _ => (Zmod.zero : type (Bit 0)))
                (fun env' s P => evalActionPropGen_archWriteFflags flen _ s P)) in H2.
      cbn beta in H2.
      apply ev_liftCtl_fwd in H2; destruct H2 as [env3 H2].
      destruct (stageDeq_fwd ISK xlen nint p lp ib1 _ t rest _ Hq1 H2) as [ib2 [H3 Hq2]].
      cbn [evalActionPropGen] in H3.
      eexists; split; [exact H3 |]; right.
      change (o @% "data" = t) in Hd; subst t.
      exists (o @% "data"), rest, ib2; split; [reflexivity |].
      split; [exact Hq2 | rewrite evalExpr_Or2; reflexivity].
    - eexists; split; [exact H1 | left; reflexivity].
  Qed.
End Interface.

Arguments wfOf {narrow} pkt.
