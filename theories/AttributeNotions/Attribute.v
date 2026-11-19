(** * Attribute

    The general attribute-based similarity notion (thesis Sec. 4.3).

    Part A holds the trusted definitions: [attr_dist f g] compares the
    full attribute vectors of two vertices with a function [f] chosen
    by the user, and [l1] (with [abs_diff]) is one such [f]. A relation
    over all attributes is written [within (attr_dist l1 g) eps].

    Part B is proved: equal attributes are always similar if [f] has a
    zero diagonal, [attr_dist f] inherits zero diagonal and symmetry
    from [f], and [attr_dist l1 g] is a pseudometric on a well-formed
    graph.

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

(** L1 distance on lists. Truncates to the shorter list; all lemmas
    that need it assume equal lengths. *)
Fixpoint l1 (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => abs_diff x y + l1 xs' ys'
  | _, _ => 0
  end.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** Absolute difference *)

Lemma abs_diff_sym : forall a b, abs_diff a b = abs_diff b a.
Proof. intros a b. unfold abs_diff. lia. Qed.

Lemma abs_diff_0_iff : forall a b, abs_diff a b = 0 <-> a = b.
Proof. intros a b. unfold abs_diff. lia. Qed.

Lemma abs_diff_triangle : forall a b c,
  abs_diff a c <= abs_diff a b + abs_diff b c.
Proof. intros a b c. unfold abs_diff. lia. Qed.

(* ================================================================= *)
(** ** L1 distance on lists *)

Lemma l1_sym : forall xs ys, l1 xs ys = l1 ys xs.
Proof.
  induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite abs_diff_sym, IH. reflexivity.
Qed.

Lemma l1_self : forall xs, l1 xs xs = 0.
Proof.
  induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite IH. unfold abs_diff. lia.
Qed.

Lemma l1_zero_iff : forall xs ys,
  length xs = length ys -> (l1 xs ys = 0 <-> xs = ys).
Proof.
  induction xs as [| x xs IH]; intros [| y ys] Hlen; simpl in *;
    try discriminate; [tauto |].
  injection Hlen as Hlen. split.
  - intros H. assert (Hxy : abs_diff x y = 0) by lia.
    assert (Hr : l1 xs ys = 0) by lia.
    apply (proj1 (abs_diff_0_iff x y)) in Hxy. apply (proj1 (IH ys Hlen)) in Hr.
    f_equal; assumption.
  - intros H. injection H as -> ->. exact (l1_self (y :: ys)).
Qed.

Lemma l1_triangle : forall xs ys zs,
  length xs = length ys -> length ys = length zs ->
  l1 xs zs <= l1 xs ys + l1 ys zs.
Proof.
  induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (abs_diff_triangle x y z). pose proof (IH ys zs H1 H2). lia.
Qed.

(* ================================================================= *)
(** ** The attribute distance for any [f] *)

(** Equal attributes are similar, for every threshold. *)
Lemma attr_dist_equal_attr : forall f g eps i j,
  (forall x, f x x = 0) ->
  attr g i = attr g j -> within (attr_dist f g) eps i j.
Proof.
  intros f g eps i j Hf H. unfold within, attr_dist.
  rewrite H, Hf. lia.
Qed.

Lemma attr_dist_zero_diag : forall f g,
  (forall x, f x x = 0) -> dist_zero_diag (num_vertices g) (attr_dist f g).
Proof. intros f g Hf i _. apply Hf. Qed.

Lemma attr_dist_sym : forall f g,
  (forall x y, f x y = f y x) -> dist_sym (num_vertices g) (attr_dist f g).
Proof. intros f g Hf i j _ _. apply Hf. Qed.

(* ================================================================= *)
(** ** The attribute distance for [l1] *)

Lemma attr_dist_l1_zero_diag : forall g,
  dist_zero_diag (num_vertices g) (attr_dist l1 g).
Proof. intros g. apply attr_dist_zero_diag, l1_self. Qed.

Lemma attr_dist_l1_sym : forall g,
  dist_sym (num_vertices g) (attr_dist l1 g).
Proof. intros g. apply attr_dist_sym, l1_sym. Qed.

(** On a well-formed graph all attribute vectors have length [dim g]. *)
Lemma attr_dist_l1_triangle : forall g,
  wf_graph g -> dist_triangle (num_vertices g) (attr_dist l1 g).
Proof.
  intros g Hwf i j k Hi Hj Hk. unfold attr_dist.
  apply l1_triangle; now rewrite !attr_length.
Qed.
