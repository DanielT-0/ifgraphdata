(** * Feature similarity

    The attribute-based similarity notion (thesis Sec. 4.3).

    The feature distance of two vertices is the L1 distance of their
    views. Two vertices are [eps]-similar ([Feat]) if that distance is
    at most [eps]. The distance satisfies the (pseudo)metric laws; its
    test decides the relation; and equal views are always similar.

    [Feat] is L1 over a view: the list [idx] says which attribute
    positions the distance uses, and that choice is the user's. In the
    individual fairness of Dwork et al. the similarity metric is
    task-specific and may use sensitive attributes ("awareness").
    Fairness Through Unawareness (FTU) is the special case that ignores
    them: [idx = unaware dim sens], all positions except the sensitive
    ones. FTU is one example notion, not the general one; an aware
    metric may include sensitive positions in [idx].

    [check_feat] is the checker's entry point for this notion: dataset,
    positions and threshold in, verdict out. A pair is a violation iff
    it is similar (distance at most [eps]) and labelled differently;
    pairs further apart impose nothing. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker.

(* ================================================================= *)
(** ** Attribute selection

    Parked here from [Similarity]; moves to [FTU] next. *)

(* idx = positions of the attributes the distance uses (for FTU, the
   non-sensitive ones; a fairness-aware metric may include sensitive
   ones) *)
Definition project (idx xs : list nat) : list nat :=
  map (fun k => nth k xs 0) idx.
Definition view (g : graph) (idx : list nat) (v : nat) : list nat :=
  project idx (attr g v).

Lemma length_project : forall idx xs, length (project idx xs) = length idx.
Proof. intros idx xs. unfold project. apply length_map. Qed.


(* ================================================================= *)
(** ** Absolute difference *)

Definition abs_diff (a b : nat) : nat := (a - b) + (b - a).

Lemma abs_diff_sym : forall a b, abs_diff a b = abs_diff b a.
Proof. intros a b. unfold abs_diff. lia. Qed.

Lemma abs_diff_0_iff : forall a b, abs_diff a b = 0 <-> a = b.
Proof. intros a b. unfold abs_diff. lia. Qed.

Lemma abs_diff_triangle : forall a b c,
  abs_diff a c <= abs_diff a b + abs_diff b c.
Proof. intros a b c. unfold abs_diff. lia. Qed.

(* ================================================================= *)
(** ** L1 distance on lists

    Truncates to the shorter list; all lemmas that need it assume
    equal lengths. *)

Fixpoint l1 (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => abs_diff x y + l1 xs' ys'
  | _, _ => 0
  end.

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
(** ** Feature distance and feature similarity *)

Definition feat_dist (g : graph) (idx : list nat) : dist :=
  fun i j => l1 (view g idx i) (view g idx j).
Definition Feat  (g : graph) (idx : list nat) (eps : nat) : rel  :=
  within  (feat_dist g idx) eps.
Definition featb (g : graph) (idx : list nat) (eps : nat) : brel :=
  withinb (feat_dist g idx) eps.

(** All views have the same length, so the list lemmas apply. *)
Lemma length_view : forall g idx i, length (view g idx i) = length idx.
Proof. intros g idx i. apply length_project. Qed.

Lemma feat_dist_zero_diag : forall g idx,
  dist_zero_diag (num_vertices g) (feat_dist g idx).
Proof. intros g idx i _. apply l1_self. Qed.

Lemma feat_dist_sym : forall g idx,
  dist_sym (num_vertices g) (feat_dist g idx).
Proof. intros g idx i j _ _. apply l1_sym. Qed.

Lemma feat_dist_triangle : forall g idx,
  dist_triangle (num_vertices g) (feat_dist g idx).
Proof.
  intros g idx i j k _ _ _. unfold feat_dist.
  apply l1_triangle; now rewrite !length_view.
Qed.

Lemma feat_dist_zero_iff : forall g idx i j,
  feat_dist g idx i j = 0 <-> view g idx i = view g idx j.
Proof.
  intros g idx i j. unfold feat_dist.
  apply l1_zero_iff. now rewrite !length_view.
Qed.

Lemma feat_decides : forall g idx eps,
  decides (num_vertices g) (Feat g idx eps) (featb g idx eps).
Proof. intros g idx eps. apply withinb_decides. Qed.

Lemma equal_view_Feat : forall g idx eps i j,
  view g idx i = view g idx j -> Feat g idx eps i j.
Proof.
  intros g idx eps i j H. unfold Feat, within.
  apply feat_dist_zero_iff in H. rewrite H. lia.
Qed.

(* ================================================================= *)
(** ** Checker entry point for the feature notion *)

Definition check_feat (D : dataset) (idx : list nat) (eps : nat) : verdict :=
  check_dist D (feat_dist (ds_graph D) idx) eps.

(** One guarantee per verdict. *)
Theorem check_feat_correct : forall D idx eps,
  match check_feat D idx eps with
  | Fair       => wf_dataset D /\ fair_ds D (Feat (ds_graph D) idx eps)
  | Unfair i j => wf_dataset D /\
                  violation (num_vertices (ds_graph D)) (label D)
                            (Feat (ds_graph D) idx eps) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D idx eps.
  exact (check_dist_correct D (feat_dist (ds_graph D) idx) eps).
Qed.

Theorem check_feat_fair_iff : forall D idx eps, wf_dataset D ->
  (check_feat D idx eps = Fair <-> fair_ds D (Feat (ds_graph D) idx eps)).
Proof.
  intros D idx eps Hwf.
  exact (check_dist_fair_iff D (feat_dist (ds_graph D) idx) eps Hwf).
Qed.

(* ================================================================= *)
(** ** Fairness Through Unawareness

    Trusted definition. [unaware dim sens]: all attribute positions
    [0 .. dim-1] except the sensitive ones [sens], in increasing
    order. Used as [idx], it gives the FTU instance of [Feat]. *)

Definition unaware (dim : nat) (sens : list nat) : list nat :=
  filter (fun k => negb (existsb (Nat.eqb k) sens)) (seq 0 dim).

Lemma in_unaware_iff : forall dim sens k,
  In k (unaware dim sens) <-> k < dim /\ ~ In k sens.
Proof.
  intros dim sens k. unfold unaware.
  rewrite filter_In, in_seq, negb_true_iff.
  assert (H : existsb (Nat.eqb k) sens = false <-> ~ In k sens).
  { rewrite <- not_true_iff_false, existsb_exists. split.
    - intros H Hin. apply H. exists k. split; [exact Hin | apply Nat.eqb_refl].
    - intros H (x & Hin & E). apply Nat.eqb_eq in E. subst. exact (H Hin). }
  rewrite H. split; intros [H1 H2]; split; auto; lia.
Qed.
