(** * AutViaCR

    Structural automorphic equivalence and colour refinement (thesis Ch. 6).

    [Aut] has no decision procedure of its own here. Its check
    reuses the CR check and adds one proof, the inclusion
    [Aut g ⊆ CR g k] for every [k]. The check is sound,
    not complete: a [Fair] verdict proves [Aut]-fairness, an
    [Unfair] verdict is only a CR-violation ([Examples.v] has a dataset
    that is [Aut]-fair and still gets [Unfair]).

    Part 1: the inclusion and the fairness corollary.
    Part 2: the check [certify_aut] and its correctness theorem. *)

From Stdlib Require Import Arith List Lia Permutation.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker.
From IFGraphData.StructuralNotions Require Import CRLists Automorphism CRSpec CRAlgorithm CRAlgorithmProof.

(* ================================================================= *)
(* ================================================================= *)
(** * Part 1: Aut ⊆ CR *)

(** Key lemma, for any initial colouring that the automorphism
    preserves: every vertex has the same colour as its image, in every
    round. An automorphism maps the neighbours of [u] onto a
    reordering of the neighbours of [phi u]. *)
Lemma aut_same_colour : forall g c0 phi,
  is_automorphism g phi ->
  (forall u, u < num_vertices g -> c0 (phi u) = c0 u) ->
  forall k u, u < num_vertices g -> same_colour g c0 k u (phi u).
Proof.
  intros g c0 phi Haut Hc0 k.
  induction k as [| k IH]; intros u Hu.
  - simpl. symmetry. now apply Hc0.
  - apply same_colour_S. split; [now apply IH |].
    exists (map phi (neighbours g u)). split.
    + apply Permutation_sym. now apply aut_neighbours.
    + apply Forall2_map_r. intros x Hx. apply IH.
      exact (neighbours_lt g u x Hx).
Qed.

Theorem Aut_sub_CR : forall g k,
  sub_on (num_vertices g) (Aut g) (CR g k).
Proof.
  intros g k i j Hi _ (phi & Haut & <-).
  apply aut_same_colour; auto.
Qed.

Corollary CR_fair_Aut_fair : forall D k,
  fair_ds D (CR (ds_graph D) k) -> fair_ds D (Aut (ds_graph D)).
Proof.
  intros D k. apply fair_antitone. apply Aut_sub_CR.
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * Part 2: the check *)

(** Inputs: [D]: dataset; [k]: number of rounds.
    Check for Aut-fairness, obtained from the CR check. No new computation.
    A Fair verdict proves Aut-fairness; an Unfair verdict is a CR-violation and
    says nothing about Aut. Proof: check_cr_correct + the inclusion. *)
Definition certify_aut (D : dataset) (k : nat) : verdict := check_cr D k.

Theorem certify_aut_correct : forall D k,
  match certify_aut D k with
  | Fair       => wf_dataset D /\ fair_ds D (Aut (ds_graph D))
  | Unfair i j => wf_dataset D /\
                  violation_ds D (CR (ds_graph D) k) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D k. unfold certify_aut.
  pose proof (check_cr_correct D k) as H.
  destruct (check_cr D k); try exact H.
  destruct H as [Hwf Hf]. split; [exact Hwf |].
  exact (CR_fair_Aut_fair D k Hf).
Qed.
