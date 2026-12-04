(** * Checker

    The verified fairness checker (thesis Ch. 4).

    Part A holds the trusted definitions: the type [verdict] of the
    checker's answers, and for a distance given as a table, the
    distance [table_dist] it reads and the shape [table_wf] it must
    have. Everything else is Part B: either proved,
    or (the search and the checks) covered by a theorem with one
    guarantee per verdict, so it need not be trusted.

    Boolean tests are internal to this file. A test [brel] is a
    separate object from the relation [rel] it is meant to compute;
    that a test decides a relation on the vertices [i, j < n] is an
    explicit proof obligation ([decides] = [sound_for] +
    [complete_for]). For a distance with a threshold the test is
    [withinb d eps], and [withinb_decides] discharges the obligation.

    [find_violation n l r] scans all pairs [i, j < n] and returns
    the first pair that the test [r] calls similar but that is labelled
    differently. It is proved once, for every test [r] and every
    relation [R], assuming only that [r] relates to [R]:
    - a returned pair is a violation of [R] if [r] is sound for [R];
    - "no pair" means fairness for [R] if [r] is complete for [R].

    Soundness and completeness live on two levels. [sound_for] and
    [complete_for] describe the test [r] against the relation [R]. At
    level of the checker, with "well-formed and fair" as the
    reference property, the [_correct] theorems state one guarantee
    per verdict: their [Fair] case is soundness, their [Unfair] case
    the valid counterexample. The [_complete] theorems state
    completeness on well-formed input.

    [check_dataset] is internal: it runs the search on a dataset and
    also tests well-formedness of the input, so a verdict carries an
    end-to-end guarantee.

    The user interface is [check_dist]: a dataset, a distance (any
    Rocq function) and a threshold; and [check_table]: the same with
    the distance given as a table, whose shape is checked first, so
    the out-of-range default of [table_dist] is never read on
    accepted input. Their theorems are stated over the relation
    alone. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** The checker's answer. Constructors: [IllFormed]: the input is
    rejected; [Unfair i j]: the pair of vertices [i], [j] is reported
    as a violation; [Fair]: no violation. *)
Inductive verdict := IllFormed | Unfair (i j : nat) | Fair.

(** Inputs: [T]: distance table, row [i] holds the distances from
    vertex [i]; [i], [j]: vertices. Entry [j] of row [i]; [0] out of
    range (never read on a table accepted by [table_wf]). *)
Definition table_dist (T : list (list nat)) : dist :=
  fun i j => nth j (nth i T []) 0.

(** Inputs: [n]: number of vertices; [T]: distance table. [T] has
    [n] rows, each of length [n]. *)
Definition table_wf (n : nat) (T : list (list nat)) : Prop :=
  length T = n /\ forall row, In row T -> length row = n.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved or covered by a per-verdict theorem
    (nothing below is trusted) *)

(* ================================================================= *)
(** ** Boolean tests *)

Definition brel := nat -> nat -> bool.

Definition sound_for (n : nat) (R : rel) (r : brel) : Prop :=
  forall i j, i < n -> j < n -> r i j = true -> R i j.
Definition complete_for (n : nat) (R : rel) (r : brel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> r i j = true.
Definition decides (n : nat) (R : rel) (r : brel) : Prop :=
  sound_for n R r /\ complete_for n R r.

(** The test for a distance with a threshold. *)
Definition withinb (d : dist) (eps : nat) : brel := fun i j => d i j <=? eps.

(** The thresholded test decides the thresholded relation. *)
Lemma withinb_decides : forall n d eps,
  decides n (within d eps) (withinb d eps).
Proof.
  intros n d eps. unfold decides, sound_for, complete_for, within, withinb.
  split; intros i j _ _ H; now apply Nat.leb_le.
Qed.

Section Checker.
  Variable n : nat.
  Variable l : nat -> nat.
  Variable r : brel.

  (* ----------------------------------------------------------------- *)
  (** ** The search *)

  (** [bad i j]: the test says similar, the labels differ. *)
  Definition bad (i j : nat) : bool := r i j && negb (l i =? l j).

  (** First [j < n] with [bad i j], if any. *)
  Definition find_col (i : nat) : option nat := find (bad i) (seq 0 n).

  (** The first hit over the given rows. *)
  Fixpoint search_rows (rows : list nat) : option (nat * nat) :=
    match rows with
    | [] => None
    | i :: rest =>
        match find_col i with
        | Some j => Some (i, j)
        | None => search_rows rest
        end
    end.

  Definition find_violation : option (nat * nat) := search_rows (seq 0 n).

  (* ----------------------------------------------------------------- *)
  (** ** Facts about the search (no relation involved) *)

  Lemma bad_iff : forall i j,
    bad i j = true <-> r i j = true /\ l i <> l j.
  Proof.
    intros i j. unfold bad.
    now rewrite andb_true_iff, negb_true_iff, Nat.eqb_neq.
  Qed.

  Lemma search_rows_some : forall rows i j,
    search_rows rows = Some (i, j) -> In i rows /\ j < n /\ bad i j = true.
  Proof.
    induction rows as [| a rest IH]; intros i j H; simpl in H.
    - discriminate.
    - destruct (find_col a) as [j' |] eqn:E.
      + injection H as <- <-. unfold find_col in E.
        apply find_some in E as [Hin Hb]. rewrite in_seq in Hin.
        split; [left; reflexivity | split; [lia | exact Hb]].
      + destruct (IH i j H) as (Hin & Hj & Hb). auto using in_cons.
  Qed.

  Lemma search_rows_none : forall rows,
    search_rows rows = None ->
    forall i j, In i rows -> j < n -> bad i j = false.
  Proof.
    induction rows as [| a rest IH]; intros H i j Hin Hj.
    - destruct Hin.
    - simpl in H. destruct (find_col a) eqn:E; [discriminate |].
      destruct Hin as [<- | Hin].
      + unfold find_col in E. apply (find_none _ _ E). rewrite in_seq. lia.
      + exact (IH H i j Hin Hj).
  Qed.

  (** A returned pair is in range, accepted by the test, and labelled
      differently. *)
  Lemma find_violation_some : forall i j,
    find_violation = Some (i, j) ->
    i < n /\ j < n /\ r i j = true /\ l i <> l j.
  Proof.
    intros i j H. unfold find_violation in H.
    destruct (search_rows_some _ _ _ H) as (Hin & Hj & Hb).
    rewrite in_seq in Hin. apply bad_iff in Hb as [Hr Hne].
    repeat split; auto; lia.
  Qed.

  (** If nothing is returned, the test accepts only equally labelled
      pairs. *)
  Lemma find_violation_none : forall i j,
    find_violation = None -> i < n -> j < n -> r i j = true ->
    l i = l j.
  Proof.
    intros i j H Hi Hj Hr. unfold find_violation in H.
    destruct (Nat.eq_dec (l i) (l j)) as [E | E]; [exact E |].
    exfalso.
    assert (Hin : In i (seq 0 n)) by (rewrite in_seq; lia).
    pose proof (search_rows_none _ H i j Hin Hj) as Hb.
    assert (Hb' : bad i j = true) by (apply bad_iff; auto).
    congruence.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** ** Correctness against a relation [R] *)

  (** A counterexample needs only soundness of the test. *)
  Theorem find_violation_some_violation : forall (R : rel) i j,
    sound_for n R r -> find_violation = Some (i, j) ->
    violation n l R i j.
  Proof.
    intros R i j Hs H.
    destruct (find_violation_some i j H) as (Hi & Hj & Hr & Hne).
    repeat split; auto.
  Qed.

  (** A "fair" result needs only completeness of the test. *)
  Theorem find_violation_none_fair : forall (R : rel),
    complete_for n R r -> find_violation = None -> fair n l R.
  Proof.
    intros R Hc H i j Hi Hj HR.
    exact (find_violation_none i j H Hi Hj (Hc i j Hi Hj HR)).
  Qed.

  Theorem find_violation_none_iff : forall (R : rel),
    decides n R r -> (find_violation = None <-> fair n l R).
  Proof.
    intros R [Hs Hc]. split.
    - exact (find_violation_none_fair R Hc).
    - intros Hfair. destruct find_violation as [[i j] |] eqn:E; [| reflexivity].
      exfalso. apply (proj1 (fair_iff_no_violation n l R) Hfair i j).
      exact (find_violation_some_violation R i j Hs E).
  Qed.

End Checker.

(* ================================================================= *)
(** ** The checker on datasets (internal)

    [check_dataset] takes a boolean test. It is not the user
    interface: users call [check_dist] below (or a notion's own
    [check_*], which goes through [check_dist]). *)

(** Inputs: [D]: dataset; [r]: boolean similarity test. *)
Definition check_dataset (D : dataset) (r : brel) : verdict :=
  if wf_datasetb D then
    match find_violation (num_vertices (ds_graph D)) (label D) r with
    | Some (i, j) => Unfair i j
    | None => Fair
    end
  else IllFormed.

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
(** ** Entry point for a distance with a threshold

    The user gives a dataset, a distance [d] and a threshold [eps];
    the similarity relation is [within d eps] (distance at most
    [eps]). A pair is a violation iff it is similar and labelled
    differently; pairs with distance above [eps] impose nothing.

    The boolean test [withinb d eps] is chosen here, and that it
    decides [within d eps] is discharged here ([withinb_decides]), so
    the theorems below speak about the relation only. The checker
    still knows no particular notion: [d] is arbitrary. *)

(** Inputs: [D]: dataset; [d]: distance; [eps]: threshold. *)
Definition check_dist (D : dataset) (d : dist) (eps : nat) : verdict :=
  check_dataset D (withinb d eps).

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
(** ** Entry point for a distance given as a table

    The distance is a table [T] (row [i] holds the distances from
    vertex [i]), read by [table_dist]. A table that is too short
    would make [table_dist] read its default [0] for the missing
    entries, silently. So the check first tests the shape
    ([table_wf]) and answers [IllFormed] if it fails. No laws are
    required of the table (no symmetry, no zero distance to itself,
    no triangle inequality). *)

Definition table_wfb (n : nat) (T : list (list nat)) : bool :=
  (length T =? n) && forallb (fun row => length row =? n) T.

Lemma table_wfb_iff : forall n T, table_wfb n T = true <-> table_wf n T.
Proof.
  intros n T. unfold table_wfb, table_wf.
  rewrite andb_true_iff, Nat.eqb_eq, forallb_forall.
  split; intros [Hl H]; split; auto; intros row Hrow; specialize (H row Hrow).
  - now apply Nat.eqb_eq.
  - now apply Nat.eqb_eq.
Qed.

(** Inputs: [D]: dataset; [T]: distance table; [eps]: threshold. *)
Definition check_table (D : dataset) (T : list (list nat)) (eps : nat) : verdict :=
  if table_wfb (num_vertices (ds_graph D)) T
  then check_dist D (table_dist T) eps
  else IllFormed.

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
