(** * Checker

    The verified fairness checker (thesis Ch. 5).

    [find_violation n label r] scans all pairs [i, j < n] and returns
    the first pair that the test [r] calls similar but that is labelled
    differently. It is proved once, for every test [r] and every
    relation [R], assuming only that [r] relates to [R]:
    - a returned pair is a violation of [R] if [r] is sound for [R];
    - "no pair" means fairness for [R] if [r] is complete for [R].

    [check_dataset] also tests well-formedness of the input, so a
    verdict carries an end-to-end guarantee. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData Require Import Graph Similarity Fairness.

Section Checker.
  Variable n : nat.
  Variable label : nat -> nat.
  Variable r : brel.

  (* ----------------------------------------------------------------- *)
  (** ** The search *)

  (** [bad i j]: the test says similar, the labels differ. *)
  Definition bad (i j : nat) : bool := r i j && negb (label i =? label j).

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
    bad i j = true <-> r i j = true /\ label i <> label j.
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
    i < n /\ j < n /\ r i j = true /\ label i <> label j.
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
    label i = label j.
  Proof.
    intros i j H Hi Hj Hr. unfold find_violation in H.
    destruct (Nat.eq_dec (label i) (label j)) as [E | E]; [exact E |].
    exfalso.
    assert (Hin : In i (seq 0 n)) by (rewrite in_seq; lia).
    pose proof (search_rows_none _ H i j Hin Hj) as Hb.
    assert (Hb' : bad i j = true) by (apply bad_iff; auto).
    congruence.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** ** Correctness against a relation [R] *)

  (** A counterexample needs only soundness of the test. *)
  Theorem find_violation_sound : forall (R : rel) i j,
    sound_for n R r -> find_violation = Some (i, j) ->
    violation n label R i j.
  Proof.
    intros R i j Hs H.
    destruct (find_violation_some i j H) as (Hi & Hj & Hr & Hne).
    repeat split; auto.
  Qed.

  (** A "fair" result needs only completeness of the test. *)
  Theorem find_violation_complete : forall (R : rel),
    complete_for n R r -> find_violation = None -> fair n label R.
  Proof.
    intros R Hc H i j Hi Hj HR.
    exact (find_violation_none i j H Hi Hj (Hc i j Hi Hj HR)).
  Qed.

  Theorem find_violation_none_iff : forall (R : rel),
    decides n R r -> (find_violation = None <-> fair n label R).
  Proof.
    intros R [Hs Hc]. split.
    - exact (find_violation_complete R Hc).
    - intros Hfair. destruct find_violation as [[i j] |] eqn:E; [| reflexivity].
      exfalso. apply (proj1 (fair_iff_no_violation n label R) Hfair i j).
      exact (find_violation_sound R i j Hs E).
  Qed.

End Checker.

(* ================================================================= *)
(** ** The checker on datasets *)

Inductive verdict := IllFormed | Unfair (i j : nat) | Fair.

Definition check_dataset (D : dataset) (r : brel) : verdict :=
  if wf_datasetb D then
    match find_violation (num_vertices (ds_graph D)) (label D) r with
    | Some (i, j) => Unfair i j
    | None => Fair
    end
  else IllFormed.

Theorem check_dataset_fair : forall D (R : rel) r,
  decides (num_vertices (ds_graph D)) R r ->
  check_dataset D r = Fair -> wf_dataset D /\ fair_ds D R.
Proof.
  intros D R r [_ Hc] H. unfold check_dataset in H.
  destruct (wf_datasetb D) eqn:Hwf; [| discriminate].
  destruct find_violation as [[i j] |] eqn:E; [discriminate |].
  split.
  - now apply wf_datasetb_iff.
  - exact (find_violation_complete _ _ r R Hc E).
Qed.

Theorem check_dataset_unfair : forall D (R : rel) r i j,
  decides (num_vertices (ds_graph D)) R r ->
  check_dataset D r = Unfair i j ->
  wf_dataset D /\ violation (num_vertices (ds_graph D)) (label D) R i j.
Proof.
  intros D R r i j [Hs _] H. unfold check_dataset in H.
  destruct (wf_datasetb D) eqn:Hwf; [| discriminate].
  destruct find_violation as [[i' j'] |] eqn:E; [| discriminate].
  injection H as <- <-. split.
  - now apply wf_datasetb_iff.
  - exact (find_violation_sound _ _ r R i' j' Hs E).
Qed.

Theorem check_dataset_illformed : forall D r,
  check_dataset D r = IllFormed -> ~ wf_dataset D.
Proof.
  intros D r H Hwf. apply wf_datasetb_iff in Hwf.
  unfold check_dataset in H. rewrite Hwf in H.
  destruct find_violation as [[i j] |]; discriminate.
Qed.
