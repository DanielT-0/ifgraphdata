(** * Fairness

    The label-level fairness specification (thesis Ch. 4).

    Part A holds the trusted definitions. A labelling is fair for a
    similarity relation [R] on the vertices [i, j < n] if any two
    similar vertices have the same label. A violation is a pair that
    witnesses the opposite. [fair_ds] and [violation_ds] are the same
    for the vertices and labels of a dataset.

    Part B is proved: fairness is the absence of violations, fairness
    is antitone in the relation, violations are monotone, and fairness
    for a union is fairness for both parts. *)

From Stdlib Require Import Arith List.
From IFGraphData.Core Require Import Graph Similarity.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** Inputs: [n]: number of vertices; [l]: labelling ([l i] is the
    label of vertex [i]); [R]: similarity relation. *)
Definition fair (n : nat) (l : nat -> nat) (R : rel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> l i = l j.

(** Inputs: [n]: number of vertices; [l]: labelling; [R]: similarity
    relation; [i], [j]: vertices. *)
Definition violation (n : nat) (l : nat -> nat) (R : rel) (i j : nat) : Prop :=
  i < n /\ j < n /\ R i j /\ l i <> l j.

(** Inputs: [D]: dataset; [R]: similarity relation. *)
Definition fair_ds (D : dataset) (R : rel) : Prop :=
  fair (num_vertices (ds_graph D)) (label D) R.

(** Inputs: [D]: dataset; [R]: similarity relation; [i], [j]:
    vertices. *)
Definition violation_ds (D : dataset) (R : rel) (i j : nat) : Prop :=
  violation (num_vertices (ds_graph D)) (label D) R i j.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

Lemma fair_iff_no_violation : forall n l R,
  fair n l R <-> forall i j, ~ violation n l R i j.
Proof.
  intros n l R. split.
  - intros H i j (Hi & Hj & HR & Hne). exact (Hne (H i j Hi Hj HR)).
  - intros H i j Hi Hj HR.
    destruct (Nat.eq_dec (l i) (l j)) as [E | E]; [exact E |].
    exfalso. exact (H i j (conj Hi (conj Hj (conj HR E)))).
Qed.

Lemma fair_antitone : forall n l R R',
  sub_on n R R' -> fair n l R' -> fair n l R.
Proof. intros n l R R' Hsub H i j Hi Hj HR. auto. Qed.

Lemma fair_union : forall n l R R',
  fair n l (rel_union R R') <-> fair n l R /\ fair n l R'.
Proof.
  intros n l R R'. unfold rel_union. split.
  - intros H. split; intros i j Hi Hj HR; apply H; auto.
  - intros [HR HR'] i j Hi Hj [H | H]; auto.
Qed.

(** A violation of a relation is a violation of every larger one. *)
Lemma violation_sub_on : forall n l R R' i j,
  sub_on n R R' -> violation n l R i j -> violation n l R' i j.
Proof.
  intros n l R R' i j Hsub (Hi & Hj & HR & Hne).
  repeat split; auto.
Qed.
