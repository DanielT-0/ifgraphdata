(** * Fairness

    The label-level fairness specification (thesis Sec. 5.3).

    A labelling is fair for a similarity relation [R] on the vertices
    [i, j < n] if any two similar vertices have the same label. A
    violation is a pair that witnesses the opposite. Fairness is
    antitone in the relation, violations are monotone, and fairness
    for a union is fairness for both parts. *)

From Stdlib Require Import Arith List.
From IFGraphData.Core Require Import Graph Similarity.

Definition fair (n : nat) (label : nat -> nat) (R : rel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> label i = label j.

Definition violation (n : nat) (label : nat -> nat) (R : rel) (i j : nat) : Prop :=
  i < n /\ j < n /\ R i j /\ label i <> label j.

Definition fair_ds (D : dataset) (R : rel) : Prop :=
  fair (num_vertices (ds_graph D)) (label D) R.

Lemma fair_iff_no_violation : forall n label R,
  fair n label R <-> forall i j, ~ violation n label R i j.
Proof.
  intros n label R. split.
  - intros H i j (Hi & Hj & HR & Hne). exact (Hne (H i j Hi Hj HR)).
  - intros H i j Hi Hj HR.
    destruct (Nat.eq_dec (label i) (label j)) as [E | E]; [exact E |].
    exfalso. exact (H i j (conj Hi (conj Hj (conj HR E)))).
Qed.

Lemma fair_antitone : forall n label R S,
  sub_on n R S -> fair n label S -> fair n label R.
Proof. intros n label R S Hsub H i j Hi Hj HR. auto. Qed.

Lemma fair_union : forall n label R S,
  fair n label (rel_union R S) <-> fair n label R /\ fair n label S.
Proof.
  intros n label R S. unfold rel_union. split.
  - intros H. split; intros i j Hi Hj HR; apply H; auto.
  - intros [HR HS] i j Hi Hj [H | H]; auto.
Qed.

(** A violation of a relation is a violation of every larger one. *)
Lemma violation_sub_on : forall n label R S i j,
  sub_on n R S -> violation n label R i j -> violation n label S i j.
Proof.
  intros n label R S i j Hsub (Hi & Hj & HR & Hne).
  repeat split; auto.
Qed.
