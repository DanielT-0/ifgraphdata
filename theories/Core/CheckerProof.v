(** * CheckerProof

    The proofs about the checker of [Checker] (thesis Ch. 4). Nothing
    here is trusted or runs.

    A test [brel] is a separate object from the relation [rel] it is
    meant to compute; that a test decides a relation on the vertices
    [i, j < n] is an explicit proof obligation ([decides] =
    [sound_for] + [complete_for]). For a distance with a threshold the
    test is [withinb d eps], and [withinb_decides] discharges it.

    [find_violation] is proved once, for every test [r] and every
    relation [R], assuming only that [r] relates to [R]: a returned
    pair is a violation of [R] if [r] is sound for [R]; "no pair"
    means fairness for [R] if [r] is complete for [R].

    Soundness and completeness live on two levels. [sound_for] and
    [complete_for] describe the test [r] against the relation [R]. At
    the level of the checker, with "well-formed and fair" as the
    reference property, the [_correct] theorems state one guarantee
    per verdict: their [Fair] case is soundness, their [Unfair] case
    the valid counterexample. The [_complete] theorems state
    completeness on well-formed input. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker.

(* ================================================================= *)
(** ** Boolean tests *)

(** A test against a relation on the vertices [i, j < n]. *)

Definition sound_for (n : nat) (R : rel) (r : brel) : Prop :=
  forall i j, i < n -> j < n -> r i j = true -> R i j.
Definition complete_for (n : nat) (R : rel) (r : brel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> r i j = true.
Definition decides (n : nat) (R : rel) (r : brel) : Prop :=
  sound_for n R r /\ complete_for n R r.

(** The thresholded test decides the thresholded relation. *)
Lemma withinb_decides : forall n d eps,
  decides n (within d eps) (withinb d eps).
Proof.
  intros n d eps. unfold decides, sound_for, complete_for, within, withinb.
  split; intros i j _ _ H; now apply Nat.leb_le.
Qed.

(* ================================================================= *)
(** ** The search *)

(** Facts about [find_violation] (no relation involved), then its
    correctness against a relation [R]. *)

Section Search.
  Variable n : nat.
  Variable l : nat -> nat.
  Variable r : brel.

  Lemma violationb_iff : forall i j,
    violationb l r i j = true <-> r i j = true /\ l i <> l j.
  Proof.
    intros i j. unfold violationb.
    now rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq.
  Qed.

  Lemma search_rows_some : forall rows i j,
    search_rows n l r rows = Some (i, j) -> In i rows /\ j < n /\ violationb l r i j = true.
  Proof.
    induction rows as [| a rest IH]; intros i j H; simpl in H.
    - discriminate.
    - destruct (find_in_row n l r a) as [j' |] eqn:E.
      + injection H as <- <-. unfold find_in_row in E.
        apply find_some in E as [Hin Hb]. rewrite in_seq in Hin.
        split; [left; reflexivity | split; [lia | exact Hb]].
      + destruct (IH i j H) as (Hin & Hj & Hb). auto using in_cons.
  Qed.

  Lemma search_rows_none : forall rows,
    search_rows n l r rows = None ->
    forall i j, In i rows -> j < n -> violationb l r i j = false.
  Proof.
    induction rows as [| a rest IH]; intros H i j Hin Hj.
    - destruct Hin.
    - simpl in H. destruct (find_in_row n l r a) eqn:E; [discriminate |].
      destruct Hin as [<- | Hin].
      + unfold find_in_row in E. apply (find_none _ _ E). rewrite in_seq. lia.
      + exact (IH H i j Hin Hj).
  Qed.

  (** A returned pair is in range, accepted by the test, and labelled
      differently. *)
  Lemma find_violation_some : forall i j,
    find_violation n l r = Some (i, j) ->
    i < n /\ j < n /\ r i j = true /\ l i <> l j.
  Proof.
    intros i j H. unfold find_violation in H.
    destruct (search_rows_some _ _ _ H) as (Hin & Hj & Hb).
    rewrite in_seq in Hin. apply violationb_iff in Hb as [Hr Hne].
    repeat split; auto; lia.
  Qed.

  (** If nothing is returned, the test accepts only equally labelled
      pairs. *)
  Lemma find_violation_none : forall i j,
    find_violation n l r = None -> i < n -> j < n -> r i j = true ->
    l i = l j.
  Proof.
    intros i j H Hi Hj Hr. unfold find_violation in H.
    destruct (Nat.eq_dec (l i) (l j)) as [E | E]; [exact E |].
    exfalso.
    assert (Hin : In i (seq 0 n)) by (rewrite in_seq; lia).
    pose proof (search_rows_none _ H i j Hin Hj) as Hb.
    assert (Hb' : violationb l r i j = true) by (apply violationb_iff; auto).
    congruence.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** ** Correctness against a relation [R]

      For [find_violation]. *)

  (** A counterexample needs only soundness of the test. *)
  Theorem find_violation_some_violation : forall (R : rel) i j,
    sound_for n R r -> find_violation n l r = Some (i, j) ->
    violation n l R i j.
  Proof.
    intros R i j Hs H.
    destruct (find_violation_some i j H) as (Hi & Hj & Hr & Hne).
    repeat split; auto.
  Qed.

  (** A "fair" result needs only completeness of the test. *)
  Theorem find_violation_none_fair : forall (R : rel),
    complete_for n R r -> find_violation n l r = None -> fair n l R.
  Proof.
    intros R Hc H i j Hi Hj HR.
    exact (find_violation_none i j H Hi Hj (Hc i j Hi Hj HR)).
  Qed.

  Theorem find_violation_none_iff : forall (R : rel),
    decides n R r -> (find_violation n l r = None <-> fair n l R).
  Proof.
    intros R [Hs Hc]. split.
    - exact (find_violation_none_fair R Hc).
    - intros Hfair. destruct (find_violation n l r) as [[i j] |] eqn:E; [| reflexivity].
      exfalso. apply (proj1 (fair_iff_no_violation n l R) Hfair i j).
      exact (find_violation_some_violation R i j Hs E).
  Qed.

End Search.

(* ================================================================= *)
(** ** The checker on datasets *)

(** For [check_dataset]: one guarantee per verdict, and completeness. *)

Theorem check_dataset_fair : forall D (R : rel) r,
  complete_for (num_vertices (ds_graph D)) R r ->
  check_dataset D r = Fair -> wf_dataset D /\ fair_ds D R.
Proof.
  intros D R r Hc H. unfold check_dataset in H.
  destruct (wf_datasetb D) eqn:Hwf; [| discriminate].
  destruct find_violation as [[i j] |] eqn:E; [discriminate |].
  split.
  - now apply wf_datasetb_iff.
  - exact (find_violation_none_fair _ _ r R Hc E).
Qed.

Theorem check_dataset_unfair : forall D (R : rel) r i j,
  sound_for (num_vertices (ds_graph D)) R r ->
  check_dataset D r = Unfair i j ->
  wf_dataset D /\ violation_ds D R i j.
Proof.
  intros D R r i j Hs H. unfold check_dataset in H.
  destruct (wf_datasetb D) eqn:Hwf; [| discriminate].
  destruct find_violation as [[i' j'] |] eqn:E; [| discriminate].
  injection H as <- <-. split.
  - now apply wf_datasetb_iff.
  - exact (find_violation_some_violation _ _ r R i' j' Hs E).
Qed.

Theorem check_dataset_illformed : forall D r,
  check_dataset D r = IllFormed -> ~ wf_dataset D.
Proof.
  intros D r H Hwf. apply wf_datasetb_iff in Hwf.
  unfold check_dataset in H. rewrite Hwf in H.
  destruct find_violation as [[i j] |]; discriminate.
Qed.

(** Completeness: a well-formed fair dataset gets [Fair]. A returned
    pair would be a violation, so soundness of the test suffices. *)
Theorem check_dataset_complete : forall D (R : rel) r,
  sound_for (num_vertices (ds_graph D)) R r -> wf_dataset D ->
  fair_ds D R -> check_dataset D r = Fair.
Proof.
  intros D R r Hs Hwf Hfair. unfold check_dataset.
  apply wf_datasetb_iff in Hwf. rewrite Hwf.
  destruct find_violation as [[i j] |] eqn:E; [| reflexivity].
  exfalso. apply (proj1 (fair_iff_no_violation _ _ R) Hfair i j).
  exact (find_violation_some_violation _ _ r R i j Hs E).
Qed.

(* ================================================================= *)
(** ** Entry point for a distance with a threshold *)

(** For [check_dist], stated over the relation [within d eps] alone. *)

(** One guarantee per verdict. *)
Theorem check_dist_correct : forall D d eps,
  match check_dist D d eps with
  | Fair       => wf_dataset D /\ fair_ds D (within d eps)
  | Unfair i j => wf_dataset D /\
                  violation_ds D (within d eps) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D d eps. unfold check_dist.
  pose proof (withinb_decides (num_vertices (ds_graph D)) d eps) as Hd.
  destruct (check_dataset D (withinb d eps)) eqn:E.
  - exact (check_dataset_illformed _ _ E).
  - exact (check_dataset_unfair _ _ _ _ _ (proj1 Hd) E).
  - exact (check_dataset_fair _ _ _ (proj2 Hd) E).
Qed.

(** Completeness on well-formed input. *)
Theorem check_dist_complete : forall D d eps,
  wf_dataset D -> fair_ds D (within d eps) ->
  check_dist D d eps = Fair.
Proof.
  intros D d eps Hwf Hfair. unfold check_dist.
  exact (check_dataset_complete D _ _
           (proj1 (withinb_decides _ d eps)) Hwf Hfair).
Qed.

(* ================================================================= *)
(** ** Entry point for a distance given as a table *)

(** For [table_wfb] and [check_table]. *)

Lemma table_wfb_iff : forall n T, table_wfb n T = true <-> table_wf n T.
Proof.
  intros n T. unfold table_wfb, table_wf.
  rewrite andb_true_iff, Nat.eqb_eq, forallb_forall.
  split; intros [Hl H]; split; auto; intros row Hrow; specialize (H row Hrow).
  - now apply Nat.eqb_eq.
  - now apply Nat.eqb_eq.
Qed.

(** One guarantee per verdict. *)
Theorem check_table_correct : forall D T eps,
  match check_table D T eps with
  | Fair       => wf_dataset D /\ table_wf (num_vertices (ds_graph D)) T /\
                  fair_ds D (within (table_dist T) eps)
  | Unfair i j => wf_dataset D /\ table_wf (num_vertices (ds_graph D)) T /\
                  violation_ds D (within (table_dist T) eps) i j
  | IllFormed  => ~ wf_dataset D \/ ~ table_wf (num_vertices (ds_graph D)) T
  end.
Proof.
  intros D T eps. unfold check_table.
  destruct (table_wfb (num_vertices (ds_graph D)) T) eqn:Ht.
  - apply table_wfb_iff in Ht.
    pose proof (check_dist_correct D (table_dist T) eps) as H.
    destruct (check_dist D (table_dist T) eps); tauto.
  - right. intro Hwf. apply table_wfb_iff in Hwf. congruence.
Qed.

(** Completeness on well-formed input. *)
Theorem check_table_complete : forall D T eps,
  wf_dataset D -> table_wf (num_vertices (ds_graph D)) T ->
  fair_ds D (within (table_dist T) eps) ->
  check_table D T eps = Fair.
Proof.
  intros D T eps Hwf Ht Hfair. unfold check_table.
  apply table_wfb_iff in Ht. rewrite Ht.
  exact (check_dist_complete D (table_dist T) eps Hwf Hfair).
Qed.
