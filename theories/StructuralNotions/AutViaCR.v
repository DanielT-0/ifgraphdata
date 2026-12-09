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
From IFGraphData.Core Require Import Graph Similarity Fairness Checker Lists.
From IFGraphData.StructuralNotions Require Import Automorphism CRRelation CRColouring.

(* ================================================================= *)
(* ================================================================= *)
(** * Part 1: Aut ⊆ CR *)

(** [card] is invariant under permutation of the list. (Here, not in
    [CRRelation], because it needs Stdlib [Permutation].) *)
Lemma card_perm : forall (P : nat -> Prop) l l' m,
  Permutation l l' -> card P l m -> card P l' m.
Proof.
  intros P l l' m Hp. revert m.
  induction Hp as [| x l l' _ IH | x y l | l l' l'' _ IH1 _ IH2]; intros m H.
  - exact H.
  - inversion H; subst.
    + apply card_in; [assumption | now apply IH].
    + apply card_out; [assumption | now apply IH].
  - inversion H; subst;
      match goal with H1 : card P (x :: l) _ |- _ => inversion H1; subst end;
      repeat (first [apply card_in; [assumption |]
                    | apply card_out; [assumption |]]);
      assumption.
  - auto.
Qed.

(** Key lemma, for any initial colouring that the automorphism
    preserves: every vertex is [CRfrom]-similar to its image, in every round. *)
Lemma aut_CRfrom : forall g c0 phi,
  is_automorphism g phi ->
  (forall u, u < num_vertices g -> c0 (phi u) = c0 u) ->
  forall k u, u < num_vertices g -> CRfrom g c0 k u (phi u).
Proof.
  intros g c0 phi Haut Hc0 k. pose proof Haut as (Hr & _).
  induction k as [| k IH]; intros u Hu.
  - simpl. symmetry. now apply Hc0.
  - cbn [CRfrom]. split; [now apply IH |]. intros v Hv.
    set (P := fun x => CRfrom g c0 k x v).
    exists (count (fun x => crfrom_relb g c0 k x v) (neighbours g u)).
    assert (Hu' : card P (neighbours g u)
                    (count (fun x => crfrom_relb g c0 k x v) (neighbours g u)))
      by (apply card_count; intros x _; apply crfrom_relb_iff).
    split; [exact Hu' |].
    apply (card_perm P (map phi (neighbours g u))).
    { apply Permutation_sym. now apply aut_neighbours. }
    apply card_map. revert Hu'. apply card_ext_in.
    intros x Hx. apply in_neighbours_iff in Hx as [Hx _].
    unfold P. pose proof (IH x Hx) as Hxphi. split; intros H.
    + exact (CRfrom_trans_all g c0 k _ _ _ (CRfrom_sym_all g c0 k _ _ Hxphi) H).
    + exact (CRfrom_trans_all g c0 k _ _ _ Hxphi H).
Qed.

Theorem Aut_sub_CR : forall g k,
  sub_on (num_vertices g) (Aut g) (CR g k).
Proof.
  intros g k i j Hi _ (phi & Haut & <-).
  apply CR_iff. apply aut_CRfrom; auto.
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
