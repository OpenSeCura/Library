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
 * A load is one atomic write (`FpuLoad.v`).
 *
 * In the contract of `FpuContract.v` an FP load is two steps: `fpuReserve rd` when it is issued
 * and `fpuFill rd v` when its data arrives, with other steps in between.  The atomic spec does
 * one `fpuWrite rd v` at the load's place in program order.  These lemmas say the two agree.
 *
 * `filled rd v a` is the architectural state of `a` with `v` already written to `rd`: the spec
 * state that has done the load.  While `rd` is reserved:
 * - `reserve_filled`: right after the reserve, it is the spec's `fpuWrite rd v` of the state before;
 * - `*_filled`: every other accepted step moves it by the same spec function as it moves
 *   `fa_arch`, returns the same values, and keeps `rd` reserved;
 * - `fill_filled`: the fill makes `fa_arch` equal to it.
 * A load that is given up instead (`fpuCancel`) leaves `fa_arch` as the reserve left it:
 * `cancel_unfilled`.
 * So a parent keeps "my spec state is `filled rd v a`" as its invariant from the reserve to the
 * fill, with `v` the data the load will return.
 *)

From Stdlib Require Import String List ZArith Zmod Zmod.Bits Lia Bool.
From Guru Require Import Primitives Library Syntax Combinators Notations Semantics.
From Fpu Require Import FpCore FpuArch SpecFpu FpuFU ImplFpu.
From Fpu Require Import FpuArchLemmas SpecFpuLemmas FpuFUProof BitVecLemmas ImplFpuLemmas RelFpu FpuContract.

Unset Implicit Arguments.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope guru_scope.

Section FpuLoad.
  Variable bm : bool.
  Variable F : FpFmt.
  Variable xlen wlen : Z.
  Local Abbreviation flen := (fmtW F).
  Variable narrow : list FpFmt.
  Local Abbreviation ISK := (IntStK (fmtW F) narrow).

  Local Abbreviation Abs := (FpuAbs F xlen).
  Local Abbreviation St := (ArchSt flen).
  Local Abbreviation arch := (fa_arch F xlen).
  Local Abbreviation resvd a r := (bitOf (fa_resv F xlen a) r).

  (* The architectural state with the load's data already in `rd`. *)
  Definition filled (rd : bits FprIdxSz) (v : bits flen) (a : Abs) : St := archSetFpr flen (arch a) rd v.

  Variable rd : bits FprIdxSz.
  Variable v : bits flen.

  Lemma neq_of_resvd : forall (a : Abs) r, resvd a rd = true -> resvd a r = false -> r <> rd.
  Proof. intros a r H1 H2 E; subst r; congruence. Qed.

  (* --- The two ends --- *)

  Theorem reserve_filled : forall (a a' : Abs),
    ReserveStep F xlen rd a true a' ->
    filled rd v a' = writeSem F (arch a) rd v /\ resvd a' rd = true.
  Proof.
    intros a a' [_ ->]; cbn [fa_arch fa_resv]; split; [reflexivity |].
    rewrite bitOf_setV, Zmod.eqb_refl; reflexivity.
  Qed.

  Theorem fill_filled : forall (a a' : Abs) ok,
    resvd a rd = true -> FillStep F xlen rd v a ok a' ->
    ok = true /\ arch a' = filled rd v a /\ resvd a' rd = false.
  Proof.
    intros a a' ok Hr [-> ->]; rewrite Hr; cbn [fa_arch fa_resv]; split; [reflexivity | split; [reflexivity |]].
    rewrite bitOf_clrV, Zmod.eqb_refl; reflexivity.
  Qed.

  (* --- In between: `rd` stays reserved --- *)

  Theorem issue_filled : forall pkt x (a a' : Abs),
    resvd a rd = true -> IssueStep bm F xlen wlen narrow pkt x a true a' ->
    filled rd v a' = execSem bm F xlen wlen narrow (filled rd v a) pkt x /\
    execRes bm F xlen wlen narrow (filled rd v a) pkt x = execRes bm F xlen wlen narrow (arch a) pkt x /\
    resvd a' rd = true.
  Proof.
    intros pkt x a a' Hr [H1 [H2 [H3 [H4 ->]]]]; cbn [fa_arch fa_resv]; unfold filled.
    assert (N1 : usesRs1 narrow pkt = true -> pktRs1 pkt <> rd) by (intros Hu; exact (neq_of_resvd a _ Hr (H1 Hu))).
    assert (N2 : usesRs2 narrow pkt = true -> pktRs2 pkt <> rd) by (intros Hu; exact (neq_of_resvd a _ Hr (H2 Hu))).
    assert (N3 : usesRs3 narrow pkt = true -> pktRs3 pkt <> rd) by (intros Hu; exact (neq_of_resvd a _ Hr (H3 Hu))).
    split; [| split; [apply execRes_setFpr_used; assumption | exact Hr]].
    symmetry; apply execSem_setFpr_comm_used; try assumption.
    intros Hw; apply (neq_of_resvd a _ Hr), H4; unfold wfOf, opWritesXV; rewrite Hw; reflexivity.
  Qed.

  Theorem intResp_filled : forall (a a' : Abs) r,
    resvd a rd = true -> IntRespStep F xlen a r a' -> filled rd v a' = filled rd v a /\ resvd a' rd = true.
  Proof.
    intros a a' r Hr H; unfold IntRespStep in H; destruct (r @% "valid").
    - destruct H as [rest [_ ->]]; split; [reflexivity | exact Hr].
    - subst a'; split; [reflexivity | exact Hr].
  Qed.

  (* A second load, to another register. *)
  Theorem reserve_other_filled : forall rd' (a a' : Abs),
    resvd a rd = true -> ReserveStep F xlen rd' a true a' ->
    filled rd v a' = archSetFs flen (filled rd v a) dirtyZ /\ resvd a' rd = true.
  Proof.
    intros rd' a a' Hr [_ ->]; cbn [fa_arch fa_resv]; split; [reflexivity |].
    rewrite bitOf_setV; destruct (Zmod.eqb rd rd'); [reflexivity | exact Hr].
  Qed.

  Theorem fill_other_filled : forall rd' v' (a a' : Abs) ok,
    resvd a rd = true -> rd' <> rd -> FillStep F xlen rd' v' a ok a' ->
    filled rd v a' = (if ok then archSetFpr flen (filled rd v a) rd' v' else filled rd v a) /\ resvd a' rd = true.
  Proof.
    intros rd' v' a a' ok Hr Hne [_ ->]; destruct ok; cbn [fa_arch fa_resv]; [| split; [reflexivity | exact Hr]].
    split; [unfold filled; apply archSetFpr_comm; exact Hne |].
    rewrite bitOf_clrV; destruct (Zmod.eqb_spec rd rd') as [E | _]; [exfalso; apply Hne; symmetry; exact E | exact Hr].
  Qed.

  (* Another load is given up. *)
  Theorem cancel_other_filled : forall rd' (a a' : Abs) ok,
    resvd a rd = true -> rd' <> rd -> CancelStep F xlen rd' a ok a' ->
    filled rd v a' = filled rd v a /\ resvd a' rd = true.
  Proof.
    intros rd' a a' ok Hr Hne [_ ->]; destruct ok; cbn [fa_arch fa_resv]; [| split; [reflexivity | exact Hr]].
    split; [reflexivity |].
    rewrite bitOf_clrV; destruct (Zmod.eqb_spec rd rd') as [E | _]; [exfalso; apply Hne; symmetry; exact E | exact Hr].
  Qed.

  (* This load is given up: the architectural state is the one the reserve left, the spec state
   * of a load that faulted after setting `fs` to Dirty. *)
  Theorem cancel_unfilled : forall (a a' : Abs),
    CancelStep F xlen rd a true a' -> arch a' = arch a /\ resvd a' rd = false.
  Proof.
    intros a a' [_ ->]; cbn [fa_arch fa_resv]; split; [reflexivity |].
    rewrite bitOf_clrV, Zmod.eqb_refl; reflexivity.
  Qed.

  Theorem read_filled : forall idx (a a' : Abs) r,
    resvd a rd = true -> ReadStep F xlen idx a r a' ->
    a' = a /\ (r @% "valid" = true -> r @% "data" = archFpr flen (filled rd v a) idx).
  Proof.
    intros idx a a' r Hr [-> H]; split; [reflexivity |]; intros Hv; destruct (H Hv) as [Hi ->].
    unfold filled; symmetry; apply archFpr_setFpr_other; exact (neq_of_resvd a _ Hr Hi).
  Qed.

  Theorem write_filled : forall idx v' (a a' : Abs),
    resvd a rd = true -> WriteStep F xlen idx v' a true a' ->
    filled rd v a' = writeSem F (filled rd v a) idx v' /\ resvd a' rd = true.
  Proof.
    intros idx v' a a' Hr [Hi ->]; cbn [fa_arch fa_resv]; split; [| exact Hr].
    unfold filled, writeSem; cbn [fa_arch].
    transitivity (archSetFs flen (archSetFpr flen (archSetFpr flen (arch a) idx v') rd v) dirtyZ); [reflexivity |].
    rewrite (archSetFpr_comm flen (arch a) idx rd) by exact (neq_of_resvd a _ Hr Hi); reflexivity.
  Qed.

  (* The CSRs and `fs` do not involve the registers. *)
  Theorem fflagsRead_filled : forall (a a' : Abs) r,
    FflagsReadStep F xlen a r a' -> a' = a /\ (r @% "valid" = true -> r @% "data" = archFflags flen (filled rd v a)).
  Proof. intros a a' r H; exact H. Qed.

  Theorem fcsrRead_filled : forall (a a' : Abs) r,
    FcsrReadStep F xlen a r a' -> a' = a /\ (r @% "valid" = true -> r @% "data" = fcsrOf F (filled rd v a)).
  Proof. intros a a' r H; exact H. Qed.

  Theorem frmRead_filled : forall (a a' : Abs) r,
    FrmReadStep F xlen a r a' -> a' = a /\ r = archFrm flen (filled rd v a).
  Proof. intros a a' r H; exact H. Qed.

  Theorem fsRead_filled : forall (a a' : Abs) r,
    FsReadStep F xlen a r a' -> a' = a /\ r = archFs flen (filled rd v a).
  Proof. intros a a' r H; exact H. Qed.

  Theorem fflagsWrite_filled : forall w (a a' : Abs),
    resvd a rd = true -> FflagsWriteStep F xlen w a true a' ->
    filled rd v a' = fflagsWriteSem F (filled rd v a) w /\ resvd a' rd = true.
  Proof. intros w a a' Hr ->; split; [reflexivity | exact Hr]. Qed.

  Theorem fcsrWrite_filled : forall w (a a' : Abs),
    resvd a rd = true -> FcsrWriteStep F xlen w a true a' ->
    filled rd v a' = fcsrWriteSem F (filled rd v a) w /\ resvd a' rd = true.
  Proof. intros w a a' Hr ->; split; [reflexivity | exact Hr]. Qed.

  Theorem frmWrite_filled : forall w (a a' : Abs) z,
    resvd a rd = true -> FrmWriteStep F xlen w a z a' ->
    filled rd v a' = frmWriteSem F (filled rd v a) w /\ resvd a' rd = true.
  Proof. intros w a a' z Hr ->; split; [reflexivity | exact Hr]. Qed.

  Theorem fsWrite_filled : forall w (a a' : Abs) z,
    resvd a rd = true -> FsWriteStep F xlen w a z a' ->
    filled rd v a' = fsWriteSem F (filled rd v a) w /\ resvd a' rd = true.
  Proof. intros w a a' z Hr ->; split; [reflexivity | exact Hr]. Qed.
End FpuLoad.
