(** * FTU

    Fairness Through Unawareness (thesis Sec. 4.3): one concrete
    attribute-based notion.

    FTU means: ignore the sensitive positions. [unaware dim sens]
    lists all positions except the sensitive ones [sens], and the FTU
    distance applies a comparison function [f] on those positions only
    ([apply_on], from [Attribute]). The comparison [f] is the user's
    choice; FTU as defined by Kusner et al. fixes none.

    FTU is one example notion, not the general one. In the individual
    fairness of Dwork et al. the similarity metric is task-specific and
    may use sensitive attributes ("awareness"); such a metric is
    another [f] for [attr_dist].

    Part A holds the trusted definitions. Part B is proved: the FTU
    distance inherits zero diagonal, symmetry and the triangle
    inequality from [f] (no well-formedness needed), and changing
    sensitive attributes leaves it unchanged, for every [f]. Part C is the
    notion's check [check_ftu], which goes through [check_dist], with
    one guarantee per verdict; the trusted definitions do not depend
    on it. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker.
From IFGraphData.AttributeNotions Require Import Attribute.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** All attribute positions [0 .. dim-1] except the sensitive ones
    [sens], in increasing order. *)
Definition unaware (dim : nat) (sens : list nat) : list nat :=
  filter (fun k => negb (existsb (Nat.eqb k) sens)) (seq 0 dim).

(** The FTU distance: [f] on the non-sensitive positions only. *)
Definition ftu_dist (g : graph) (f : list nat -> list nat -> nat) (sens : list nat) : dist :=
  attr_dist (apply_on f (unaware (dim g) sens)) g.

(** Two attribute vectors agree off the sensitive positions. *)
Definition agree_off (dim : nat) (sens : list nat) (x x' : list nat) : Prop :=
  forall k, k < dim -> ~ In k sens -> nth k x 0 = nth k x' 0.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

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

(* ================================================================= *)
(** ** The FTU distance inherits the laws of [f]

    All projected vectors have the same length, so no well-formedness
    is needed. *)

Lemma ftu_dist_zero_diag : forall g f sens,
  vec_zero_diag f -> dist_zero_diag (num_vertices g) (ftu_dist g f sens).
Proof. intros g f sens Hf. apply attr_dist_zero_diag, apply_on_zero_diag, Hf. Qed.

Lemma ftu_dist_sym : forall g f sens,
  vec_sym f -> dist_sym (num_vertices g) (ftu_dist g f sens).
Proof. intros g f sens Hf. apply attr_dist_sym, apply_on_sym, Hf. Qed.

Lemma ftu_dist_triangle : forall g f sens,
  vec_triangle f -> dist_triangle (num_vertices g) (ftu_dist g f sens).
Proof. intros g f sens Hf. apply attr_dist_apply_on_triangle, Hf. Qed.

(* ================================================================= *)
(** ** Sensitive attributes do not matter *)

Lemma project_agree_off : forall dim sens x x',
  agree_off dim sens x x' ->
  project (unaware dim sens) x = project (unaware dim sens) x'.
Proof.
  intros dim sens x x' H. unfold project. apply map_ext_in.
  intros k Hk. apply in_unaware_iff in Hk as [Hk Hs]. exact (H k Hk Hs).
Qed.

(** Two graphs of the same dimension whose attribute vectors of [i]
    and [j] agree off the sensitive positions give the same FTU
    distance of [i] and [j]. *)
Lemma ftu_dist_sens_irrelevant : forall g g' f sens i j,
  dim g = dim g' ->
  agree_off (dim g) sens (attr g i) (attr g' i) ->
  agree_off (dim g) sens (attr g j) (attr g' j) ->
  ftu_dist g f sens i j = ftu_dist g' f sens i j.
Proof.
  intros g g' f sens i j Hdim Hi Hj. unfold ftu_dist, attr_dist, apply_on.
  rewrite <- Hdim.
  now rewrite (project_agree_off _ _ _ _ Hi), (project_agree_off _ _ _ _ Hj).
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * Part C: the check for FTU

    Dataset, comparison function, sensitive positions and threshold
    in, verdict out. A pair
    is a violation iff it is similar (FTU distance at most [eps]) and
    labelled differently; pairs further apart impose nothing. *)

Definition check_ftu (D : dataset) (f : list nat -> list nat -> nat)
                     (sens : list nat) (eps : nat) : verdict :=
  check_dist D (ftu_dist (ds_graph D) f sens) eps.

(** One guarantee per verdict. *)
Theorem check_ftu_correct : forall D f sens eps,
  match check_ftu D f sens eps with
  | Fair       => wf_dataset D /\ fair_ds D (within (ftu_dist (ds_graph D) f sens) eps)
  | Unfair i j => wf_dataset D /\
                  violation (num_vertices (ds_graph D)) (label D)
                            (within (ftu_dist (ds_graph D) f sens) eps) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D f sens eps.
  exact (check_dist_correct D (ftu_dist (ds_graph D) f sens) eps).
Qed.

Theorem check_ftu_fair_iff : forall D f sens eps, wf_dataset D ->
  (check_ftu D f sens eps = Fair <->
   fair_ds D (within (ftu_dist (ds_graph D) f sens) eps)).
Proof.
  intros D f sens eps Hwf.
  exact (check_dist_fair_iff D (ftu_dist (ds_graph D) f sens) eps Hwf).
Qed.
