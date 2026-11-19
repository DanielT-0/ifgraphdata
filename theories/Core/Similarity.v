(** * Similarity

    The similarity layer (thesis Sec. 4.3).

    A similarity notion is a relation [rel] on vertices: the
    mathematical notion. A boolean test [brel] is a separate object.
    That a test decides a relation on the vertices [i, j < n] is an
    explicit proof obligation ([decides] = [sound_for] + [complete_for]),
    discharged once per notion.

    Also here: laws of relations on [i, j < n], distances with a
    threshold ([within], [withinb], threshold [<=]), the metric laws as
    separate predicates (strictly, pseudometric laws), and attribute
    selection ([project], [view]). *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph.

(* ================================================================= *)
(** ** Relations and boolean tests *)

Definition rel  := nat -> nat -> Prop.
Definition brel := nat -> nat -> bool.

Definition sound_for (n : nat) (R : rel) (r : brel) : Prop :=
  forall i j, i < n -> j < n -> r i j = true -> R i j.
Definition complete_for (n : nat) (R : rel) (r : brel) : Prop :=
  forall i j, i < n -> j < n -> R i j -> r i j = true.
Definition decides (n : nat) (R : rel) (r : brel) : Prop :=
  sound_for n R r /\ complete_for n R r.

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
Definition within  (d : dist) (eps : nat) : rel  := fun i j => d i j <= eps.
Definition withinb (d : dist) (eps : nat) : brel := fun i j => d i j <=? eps.

Definition dist_zero_diag (n : nat) (d : dist) : Prop :=
  forall i, i < n -> d i i = 0.
Definition dist_sym (n : nat) (d : dist) : Prop :=
  forall i j, i < n -> j < n -> d i j = d j i.
Definition dist_triangle (n : nat) (d : dist) : Prop :=
  forall i j k, i < n -> j < n -> k < n -> d i k <= d i j + d j k.

(** The thresholded test decides the thresholded relation. *)
Lemma withinb_decides : forall n d eps,
  decides n (within d eps) (withinb d eps).
Proof.
  intros n d eps. unfold decides, sound_for, complete_for, within, withinb.
  split; intros i j _ _ H; now apply Nat.leb_le.
Qed.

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

(* ================================================================= *)
(** ** Attribute selection *)

(* idx = positions of the attributes the distance uses (for FTU, the
   non-sensitive ones; a fairness-aware metric may include sensitive
   ones) *)
Definition project (idx xs : list nat) : list nat :=
  map (fun k => nth k xs 0) idx.
Definition view (g : graph) (idx : list nat) (v : nat) : list nat :=
  project idx (attr g v).

Lemma length_project : forall idx xs, length (project idx xs) = length idx.
Proof. intros idx xs. unfold project. apply length_map. Qed.
