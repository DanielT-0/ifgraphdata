(** * FTU

    Fairness Through Unawareness (thesis Ch. 5): one concrete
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
    distance inherits [f x x = 0], symmetry and the triangle
    inequality from [f] (no well-formedness needed), and changing
    sensitive attributes leaves it unchanged, for every [f]. Its last
    section is the notion's check [check_ftu], which goes through
    [check_attr], with one guarantee per verdict; the trusted
    definitions do not depend on it. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness.
From IFGraphData.AttributeNotions Require Import Attribute.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** Inputs: [dim]: number of attribute positions; [sens]: sensitive
    attribute positions. All positions [0 .. dim-1] except those in
    [sens], in increasing order. *)
Definition unaware (dim : nat) (sens : list nat) : list nat :=
  filter (fun k => negb (existsb (Nat.eqb k) sens)) (seq 0 dim).

(** Inputs: [f]: comparison function; [sens]: sensitive attribute
    positions; [g]: graph. The FTU distance: [f] on the non-sensitive
    positions only. *)
Definition ftu_dist (f : attr_cmp) (sens : list nat) (g : graph) : dist :=
  attr_dist (apply_on f (unaware (dim g) sens)) g.

(** Inputs: [sens]: sensitive attribute positions; [x], [x']:
    attribute vectors. The two vectors are equal at every position
    outside [sens]. *)
Definition same_except (sens : list nat) (x x' : list nat) : Prop :=
  forall k, ~ In k sens -> nth k x 0 = nth k x' 0.

(** Inputs: [g]: graph; [sens]: sensitive attribute positions.
    Every sensitive position is an attribute position of [g]. *)
Definition sens_valid (g : graph) (sens : list nat) : Prop :=
  forall s, In s sens -> s < dim g.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved, and the check with its guarantees (nothing below is
    trusted) *)

(* Imported only after Part A: an untrusted file in scope while the
   trusted definitions are read could shadow a name or a notation. *)
From IFGraphData.Core Require Import Checker CheckerProof.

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

Lemma ftu_dist_self_zero : forall f sens g,
  attr_cmp_self_zero f -> dist_self_zero (num_vertices g) (ftu_dist f sens g).
Proof. intros f sens g Hf. apply attr_dist_self_zero, apply_on_self_zero, Hf. Qed.

Lemma ftu_dist_sym : forall f sens g,
  attr_cmp_sym f -> dist_sym (num_vertices g) (ftu_dist f sens g).
Proof. intros f sens g Hf. apply attr_dist_sym, apply_on_sym, Hf. Qed.

Lemma ftu_dist_triangle : forall f sens g,
  attr_cmp_triangle f -> dist_triangle (num_vertices g) (ftu_dist f sens g).
Proof. intros f sens g Hf. apply attr_dist_apply_on_triangle, Hf. Qed.

(* ================================================================= *)
(** ** Sensitive attributes do not matter *)

Lemma project_same_except : forall dim sens x x',
  same_except sens x x' ->
  project (unaware dim sens) x = project (unaware dim sens) x'.
Proof.
  intros dim sens x x' H. unfold project. apply map_ext_in.
  intros k Hk. apply in_unaware_iff in Hk as [_ Hs]. exact (H k Hs).
Qed.

(** Two graphs of the same dimension whose attribute vectors of [i]
    and [j] are the same except at the sensitive positions give the
    same FTU distance of [i] and [j]. *)
Lemma ftu_dist_sens_irrelevant : forall g g' f sens i j,
  dim g = dim g' ->
  same_except sens (attr g i) (attr g' i) ->
  same_except sens (attr g j) (attr g' j) ->
  ftu_dist f sens g i j = ftu_dist f sens g' i j.
Proof.
  intros g g' f sens i j Hdim Hi Hj. unfold ftu_dist, attr_dist, apply_on.
  rewrite <- Hdim.
  now rewrite (project_same_except _ _ _ _ Hi), (project_same_except _ _ _ _ Hj).
Qed.

(* ================================================================= *)
(** ** The check

    Kept in this file: a few lines of code and two short proofs, not
    worth a file of their own.

    Dataset, comparison function, sensitive positions and threshold
    in, verdict out. The check first tests that every sensitive
    position is an attribute position ([s < dim]); if not, the input
    is ill-formed. Otherwise a pair is a violation iff it is similar
    (FTU distance at most [eps]) and labelled differently; pairs
    further apart impose nothing. *)

(** Inputs: [D]: dataset; [f]: comparison function; [sens]:
    sensitive attribute positions; [eps]: threshold. *)
Definition check_ftu (D : dataset) (f : attr_cmp)
                     (sens : list nat) (eps : nat) : verdict :=
  if forallb (fun s => s <? dim (ds_graph D)) sens
  then check_attr D (apply_on f (unaware (dim (ds_graph D)) sens)) eps
  else IllFormed.

Lemma sens_valid_iff : forall g sens,
  forallb (fun s => s <? dim g) sens = true <-> sens_valid g sens.
Proof.
  intros g sens. unfold sens_valid. rewrite forallb_forall.
  split; intros H s Hs; apply Nat.ltb_lt; auto.
Qed.

Lemma sens_invalid_iff : forall g sens,
  forallb (fun s => s <? dim g) sens = false <-> ~ sens_valid g sens.
Proof. intros g sens. now rewrite <- not_true_iff_false, sens_valid_iff. Qed.

(** One guarantee per verdict. *)
Theorem check_ftu_correct : forall D f sens eps,
  match check_ftu D f sens eps with
  | Fair       => wf_dataset D /\ sens_valid (ds_graph D) sens /\
                  fair_ds D (within (ftu_dist f sens (ds_graph D)) eps)
  | Unfair i j => wf_dataset D /\ sens_valid (ds_graph D) sens /\
                  violation_ds D (within (ftu_dist f sens (ds_graph D)) eps) i j
  | IllFormed  => ~ wf_dataset D \/ ~ sens_valid (ds_graph D) sens
  end.
Proof.
  intros D f sens eps. unfold check_ftu.
  destruct (forallb (fun s => s <? dim (ds_graph D)) sens) eqn:Hs.
  - rewrite sens_valid_iff in Hs.
    pose proof (check_attr_correct D (apply_on f (unaware (dim (ds_graph D)) sens)) eps)
      as H.
    destruct (check_attr D (apply_on f (unaware (dim (ds_graph D)) sens)) eps);
      try tauto.
  - right. now apply sens_invalid_iff.
Qed.

(** Completeness on well-formed input. *)
Theorem check_ftu_complete : forall D f sens eps,
  wf_dataset D /\ sens_valid (ds_graph D) sens ->
  fair_ds D (within (ftu_dist f sens (ds_graph D)) eps) ->
  check_ftu D f sens eps = Fair.
Proof.
  intros D f sens eps [Hwf Hs] Hfair. unfold check_ftu.
  apply sens_valid_iff in Hs. rewrite Hs.
  exact (check_attr_complete D (apply_on f (unaware (dim (ds_graph D)) sens)) eps
           Hwf Hfair).
Qed.
