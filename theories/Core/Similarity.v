(** * Similarity

    The similarity layer (thesis Sec. 4.3).

    A similarity notion is a relation [rel] on vertices: the
    mathematical notion. Every notion reaches the checker as a
    distance [dist] with a threshold [eps]; the relation is
    [within d eps] (distance at most [eps]).

    Also here: inclusion and union of relations, the laws of relations
    on [i, j < n], and the metric laws of distances as separate
    predicates (strictly, pseudometric laws).

    Boolean tests and the proof obligation that a test decides a
    relation are internal to the checker ([Checker]). *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.

(* ================================================================= *)
(** ** Relations *)

Definition rel := nat -> nat -> Prop.

(* ================================================================= *)
(** ** Inclusion, union, and laws on [i, j < n] *)

Definition sub_on (n : nat) (R S : rel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> S i j.
Definition rel_union (R S : rel) : rel := fun i j => R i j \/ S i j.

Definition refl_on (n : nat) (R : rel) : Prop :=
  forall i, i < n -> R i i.
Definition sym_on (n : nat) (R : rel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> R j i.
Definition trans_on (n : nat) (R : rel) : Prop :=
  forall i j k, i < n -> j < n -> k < n -> R i j -> R j k -> R i k.

Lemma sub_on_refl : forall n R, sub_on n R R.
Proof. intros n R i j _ _ H. exact H. Qed.

Lemma sub_on_trans : forall n R S T,
  sub_on n R S -> sub_on n S T -> sub_on n R T.
Proof. intros n R S T HRS HST i j Hi Hj H. auto. Qed.

(* ================================================================= *)
(** ** Distances with a threshold *)

Definition dist := nat -> nat -> nat.
Definition within (d : dist) (eps : nat) : rel := fun i j => d i j <= eps.

Definition dist_zero_diag (n : nat) (d : dist) : Prop :=
  forall i, i < n -> d i i = 0.
Definition dist_sym (n : nat) (d : dist) : Prop :=
  forall i j, i < n -> j < n -> d i j = d j i.
Definition dist_triangle (n : nat) (d : dist) : Prop :=
  forall i j k, i < n -> j < n -> k < n -> d i k <= d i j + d j k.

Lemma within_refl : forall n d eps,
  dist_zero_diag n d -> refl_on n (within d eps).
Proof.
  intros n d eps Hz i Hi. unfold within. rewrite (Hz i Hi). lia.
Qed.

Lemma within_sym : forall n d eps,
  dist_sym n d -> sym_on n (within d eps).
Proof.
  intros n d eps Hs i j Hi Hj H. unfold within in *.
  rewrite (Hs j i Hj Hi). exact H.
Qed.

Lemma within_mono : forall n d eps eps',
  eps <= eps' -> sub_on n (within d eps) (within d eps').
Proof.
  intros n d eps eps' Hle i j _ _ H. unfold within in *. lia.
Qed.

(** At eps = 0 a distance with the triangle inequality gives a
    transitive relation (with zero diagonal and symmetry: an equivalence). *)
Lemma within_0_trans : forall n d,
  dist_triangle n d -> trans_on n (within d 0).
Proof.
  intros n d Ht i j k Hi Hj Hk Hij Hjk. unfold within in *.
  pose proof (Ht i j k Hi Hj Hk). lia.
Qed.
