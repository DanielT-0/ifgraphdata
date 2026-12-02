(** * Attribute

    The general attribute-based similarity notion (thesis Sec. 4.3).

    Part A holds the trusted definitions: [attr_dist f g] compares the
    full attribute vectors of two vertices with a comparison function
    [f] chosen by the user. A small toolbox offers such functions:
    [sum_abs_diff] (sum of absolute differences), [max_abs_diff]
    (largest absolute difference) and [count_diff] (number of differing
    positions); [apply_on f idx] restricts any [f] to the positions
    [idx]. The laws a comparison function may have are [vec_zero_diag],
    [vec_sym] and [vec_triangle]. A relation over all attributes is
    written [within (attr_dist f g) eps].

    Part B is proved: the three toolbox functions satisfy all three
    laws, [apply_on] keeps them, and [attr_dist f] inherits them from
    [f] (the triangle inequality on a well-formed graph, or for
    [apply_on f idx] on any graph). Equal attributes are always similar
    if [f] has a zero diagonal.

    This file knows neither the fairness specification nor the
    checker. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** The distance of two vertices is [f] applied to their attribute
    vectors. *)
Definition attr_dist (f : list nat -> list nat -> nat) (g : graph) : dist :=
  fun i j => f (attr g i) (attr g j).

(** Absolute difference of two natural numbers. *)
Definition abs_diff (a b : nat) : nat := (a - b) + (b - a).

(** The three comparison functions below truncate to the shorter
    list; the triangle law assumes equal lengths. *)

(** Sum of the absolute differences, position by position. *)
Fixpoint sum_abs_diff (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => abs_diff x y + sum_abs_diff xs' ys'
  | _, _ => 0
  end.

(** Largest absolute difference at any position. *)
Fixpoint max_abs_diff (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => Nat.max (abs_diff x y) (max_abs_diff xs' ys')
  | _, _ => 0
  end.

(** Number of positions where the vectors differ. *)
Fixpoint count_diff (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => (if Nat.eqb x y then 0 else 1) + count_diff xs' ys'
  | _, _ => 0
  end.

(** The entries of [xs] at the positions [idx], in the order of [idx]. *)
Definition project (idx xs : list nat) : list nat :=
  map (fun k => nth k xs 0) idx.

(** [f] applied on the positions [idx] only. *)
Definition apply_on (f : list nat -> list nat -> nat) (idx : list nat)
  : list nat -> list nat -> nat :=
  fun x y => f (project idx x) (project idx y).

(** Laws of a comparison function on vectors. *)
Definition vec_zero_diag (f : list nat -> list nat -> nat) : Prop :=
  forall x, f x x = 0.
Definition vec_sym (f : list nat -> list nat -> nat) : Prop :=
  forall x y, f x y = f y x.
Definition vec_triangle (f : list nat -> list nat -> nat) : Prop :=
  forall x y z, length x = length y -> length y = length z ->
                f x z <= f x y + f y z.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** Absolute difference *)

Lemma abs_diff_sym : forall a b, abs_diff a b = abs_diff b a.
Proof. intros a b. unfold abs_diff. lia. Qed.

Lemma abs_diff_triangle : forall a b c,
  abs_diff a c <= abs_diff a b + abs_diff b c.
Proof. intros a b c. unfold abs_diff. lia. Qed.

(* ================================================================= *)
(** ** Sum of absolute differences *)

Lemma sum_abs_diff_zero_diag : vec_zero_diag sum_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite IH. unfold abs_diff. lia.
Qed.

Lemma sum_abs_diff_sym : vec_sym sum_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite abs_diff_sym, IH. reflexivity.
Qed.

Lemma sum_abs_diff_triangle : vec_triangle sum_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (abs_diff_triangle x y z). pose proof (IH ys zs H1 H2). lia.
Qed.

(* ================================================================= *)
(** ** Largest absolute difference *)

Lemma max_abs_diff_zero_diag : vec_zero_diag max_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite IH. unfold abs_diff. lia.
Qed.

Lemma max_abs_diff_sym : vec_sym max_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite abs_diff_sym, IH. reflexivity.
Qed.

Lemma max_abs_diff_triangle : vec_triangle max_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (abs_diff_triangle x y z). pose proof (IH ys zs H1 H2). lia.
Qed.

(* ================================================================= *)
(** ** Number of differing positions *)

Lemma count_diff_zero_diag : vec_zero_diag count_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite Nat.eqb_refl, IH. reflexivity.
Qed.

Lemma count_diff_sym : vec_sym count_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite Nat.eqb_sym, IH. reflexivity.
Qed.

Lemma count_diff_triangle : vec_triangle count_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (IH ys zs H1 H2).
  destruct (Nat.eqb_spec x y), (Nat.eqb_spec y z), (Nat.eqb_spec x z);
    subst; try contradiction; lia.
Qed.

(* ================================================================= *)
(** ** Restriction to positions *)

Lemma length_project : forall idx xs, length (project idx xs) = length idx.
Proof. intros idx xs. unfold project. apply length_map. Qed.

Lemma apply_on_zero_diag : forall f idx,
  vec_zero_diag f -> vec_zero_diag (apply_on f idx).
Proof. intros f idx Hf x. apply Hf. Qed.

Lemma apply_on_sym : forall f idx,
  vec_sym f -> vec_sym (apply_on f idx).
Proof. intros f idx Hf x y. apply Hf. Qed.

(** Projected vectors all have length [length idx], so no length
    hypotheses are needed. *)
Lemma apply_on_triangle : forall f idx, vec_triangle f ->
  forall x y z, apply_on f idx x z <= apply_on f idx x y + apply_on f idx y z.
Proof.
  intros f idx Hf x y z. unfold apply_on.
  apply Hf; now rewrite !length_project.
Qed.

(* ================================================================= *)
(** ** The attribute distance *)

(** Equal attributes are similar, for every threshold. *)
Lemma attr_dist_equal_attr : forall f g eps i j,
  vec_zero_diag f ->
  attr g i = attr g j -> within (attr_dist f g) eps i j.
Proof.
  intros f g eps i j Hf H. unfold within, attr_dist.
  rewrite H, Hf. lia.
Qed.

Lemma attr_dist_zero_diag : forall f g,
  vec_zero_diag f -> dist_zero_diag (num_vertices g) (attr_dist f g).
Proof. intros f g Hf i _. apply Hf. Qed.

Lemma attr_dist_sym : forall f g,
  vec_sym f -> dist_sym (num_vertices g) (attr_dist f g).
Proof. intros f g Hf i j _ _. apply Hf. Qed.

(** On a well-formed graph all attribute vectors have length [dim g]. *)
Lemma attr_dist_triangle : forall f g,
  vec_triangle f -> wf_graph g -> dist_triangle (num_vertices g) (attr_dist f g).
Proof.
  intros f g Hf Hwf i j k Hi Hj Hk. unfold attr_dist.
  apply Hf; now rewrite !attr_length.
Qed.

(** With [apply_on] no well-formedness is needed. *)
Lemma attr_dist_apply_on_triangle : forall f idx g,
  vec_triangle f -> dist_triangle (num_vertices g) (attr_dist (apply_on f idx) g).
Proof.
  intros f idx g Hf i j k _ _ _. unfold attr_dist.
  apply apply_on_triangle, Hf.
Qed.
