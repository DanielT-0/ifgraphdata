(** * Similarity

    Similarity relations and distances on vertices. A notion reaches
    the checker as a distance [d] with a threshold [eps]; its
    similarity relation is [within d eps]. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(* ================================================================= *)
(** ** Relations *)

(** A similarity relation on vertices. *)
Definition rel := nat -> nat -> Prop.

(* ================================================================= *)
(** ** Inclusion, union, and laws on [i, j < n] *)

(** Inputs: [n]: number of vertices; [R], [R']: relations. [R']
    includes [R] on the vertices: every pair [i, j < n] related by
    [R] is related by [R']. *)
Definition sub_on (n : nat) (R R' : rel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> R' i j.

(** Inputs: [R], [R']: relations. A pair is related by the union iff
    it is related by [R] or by [R']. *)
Definition rel_union (R R' : rel) : rel := fun i j => R i j \/ R' i j.

(** Inputs (all three laws): [n]: number of vertices; [R]: relation.
    Each law is required on the vertices [i, j, k < n] only. *)
Definition refl_on (n : nat) (R : rel) : Prop :=
  forall i, i < n -> R i i.
Definition sym_on (n : nat) (R : rel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> R j i.
Definition trans_on (n : nat) (R : rel) : Prop :=
  forall i j k, i < n -> j < n -> k < n -> R i j -> R j k -> R i k.

(** Inputs: [n]: number of vertices; [R]: relation. [R] is an
    equivalence relation on the vertices. *)
Definition equiv_on (n : nat) (R : rel) : Prop :=
  refl_on n R /\ sym_on n R /\ trans_on n R.

(* ================================================================= *)
(** ** Distances with a threshold *)

(** A distance between vertices. *)
Definition dist := nat -> nat -> nat.

(** Inputs: [d]: distance; [eps]: threshold. Two vertices are similar
    iff their distance is at most [eps]. *)
Definition within (d : dist) (eps : nat) : rel := fun i j => d i j <= eps.

(** Inputs (all three laws): [n]: number of vertices; [d]: distance.
    Each law is required on the vertices [i, j, k < n] only. *)
Definition dist_self_zero (n : nat) (d : dist) : Prop :=
  forall i, i < n -> d i i = 0.
Definition dist_sym (n : nat) (d : dist) : Prop :=
  forall i j, i < n -> j < n -> d i j = d j i.
Definition dist_triangle (n : nat) (d : dist) : Prop :=
  forall i j k, i < n -> j < n -> k < n -> d i k <= d i j + d j k.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

Lemma sub_on_refl : forall n R, sub_on n R R.
Proof. intros n R i j _ _ H. exact H. Qed.

Lemma sub_on_trans : forall n R R' R'',
  sub_on n R R' -> sub_on n R' R'' -> sub_on n R R''.
Proof. intros n R R' R'' H1 H2 i j Hi Hj H. auto. Qed.

Lemma within_refl : forall n d eps,
  dist_self_zero n d -> refl_on n (within d eps).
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

(** At [eps = 0], a distance with the triangle inequality gives a
    transitive relation. *)
Lemma within_0_trans : forall n d,
  dist_triangle n d -> trans_on n (within d 0).
Proof.
  intros n d Ht i j k Hi Hj Hk Hij Hjk. unfold within in *.
  pose proof (Ht i j k Hi Hj Hk). lia.
Qed.
