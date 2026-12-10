(** * CRSpec

    Colour refinement (1-WL), the specification (thesis Ch. 5). After
    Kiefer 2020, Def. 2.1: a vertex's colour after [k+1] rounds is the
    pair of its colour after [k] rounds and the multiset of its
    neighbours' colours after [k] rounds. [same_colour] says that two
    vertices get equal colours, unfolding the equality: pairs are
    equal componentwise, and multisets are equal if one is a
    reordering of the other (multiset = unordered collection, Grohe et
    al. 2021, fn. 1). The stable colouring follows Kiefer p. 8: a
    round is stable if the next round splits no colour class.

    This file is the specification; [CRAlgorithm] computes it.

    Part A holds the trusted definitions: [same_colour] (any initial
    colouring [c0]), the structural notion [CR] (uniform initial
    colour), [stable_at], [same_colour_inf] and [CR_inf].

    Part B is proved: [same_colour] is an equivalence that gets finer
    with every round, round 1 of [CR] is equal degree, regular graphs
    are not split; stability persists, and round [n] is stable
    ([stable_at_n]: at most [n] colour classes), so [same_colour_inf]
    is [same_colour] after [n] rounds ([same_colour_inf_iff_n]). *)

From Stdlib Require Import Arith Bool List Lia Permutation.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Lists.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** Inputs: [g]: graph; [c0]: initial colouring; [k]: number of rounds;
    [i], [j]: vertices. [i] and [j] have the same colour after [k] rounds. *)
Fixpoint same_colour (g : graph) (c0 : nat -> list nat) (k : nat) (i j : nat) : Prop :=
  match k with
  | 0 => c0 i = c0 j
  | S k' => same_colour g c0 k' i j /\
      exists l, Permutation l (neighbours g j) /\
                Forall2 (same_colour g c0 k') (neighbours g i) l
  end.

(** Inputs: [g]: graph; [k]: number of rounds. The structural notion:
    all vertices start with the same colour. *)
Definition CR (g : graph) (k : nat) : rel := same_colour g (fun _ => []) k.

(** Inputs: [g], [c0], [k]. Round [k+1] splits no colour class. *)
Definition stable_at (g : graph) (c0 : nat -> list nat) (k : nat) : Prop :=
  forall i j, i < num_vertices g -> j < num_vertices g ->
    (same_colour g c0 k i j <-> same_colour g c0 (S k) i j).

(** Inputs: [g], [c0], [i], [j]. Same colour in the stable colouring. *)
Definition same_colour_inf (g : graph) (c0 : nat -> list nat) : rel :=
  fun i j => exists k, stable_at g c0 k /\ same_colour g c0 k i j.

(** Inputs: [g]. The stable structural notion (uniform start). *)
Definition CR_inf (g : graph) : rel := same_colour_inf g (fun _ => []).

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(** The step clause is a [reorder] ([Lists]). *)
Lemma same_colour_S : forall g c0 k i j,
  same_colour g c0 (S k) i j <->
  same_colour g c0 k i j /\
  reorder (same_colour g c0 k) (neighbours g i) (neighbours g j).
Proof. intros. reflexivity. Qed.

Lemma neighbours_lt : forall g i u,
  In u (neighbours g i) -> u < num_vertices g.
Proof. intros g i u H. now apply in_neighbours_iff in H. Qed.

(* ================================================================= *)
(** ** An equivalence that gets finer with every round *)

Section Laws.
  Variable g : graph.
  Variable c0 : nat -> list nat.

  (** The three laws hold for all vertices, in range or not. *)

  Lemma same_colour_refl_all : forall k i, same_colour g c0 k i i.
  Proof.
    induction k as [| k IH]; intros i; [reflexivity |].
    apply same_colour_S. split; [apply IH |].
    apply reorder_refl. intros x _. apply IH.
  Qed.

  Lemma same_colour_sym_all : forall k i j,
    same_colour g c0 k i j -> same_colour g c0 k j i.
  Proof.
    induction k as [| k IH]; intros i j; [now intros H; symmetry |].
    rewrite !same_colour_S. intros [H1 H2]. split; [now apply IH |].
    now apply reorder_sym.
  Qed.

  Lemma same_colour_trans_all : forall k i j l,
    same_colour g c0 k i j -> same_colour g c0 k j l -> same_colour g c0 k i l.
  Proof.
    induction k as [| k IH]; intros i j l; [simpl; congruence |].
    rewrite !same_colour_S. intros [H1 H2] [H3 H4].
    split; [exact (IH _ _ _ H1 H3) |].
    exact (reorder_trans _ _ _ _ _ IH H2 H4).
  Qed.

  Lemma same_colour_refines : forall k i j,
    same_colour g c0 (S k) i j -> same_colour g c0 k i j.
  Proof. intros k i j H. exact (proj1 H). Qed.

  Lemma same_colour_le_all : forall k k',
    k <= k' -> forall i j, same_colour g c0 k' i j -> same_colour g c0 k i j.
  Proof.
    intros k k' Hle. induction Hle as [| k' _ IH]; intros i j H; [exact H |].
    apply IH. exact (proj1 H).
  Qed.

  Theorem same_colour_refines_le : forall k k',
    k <= k' ->
    sub_on (num_vertices g) (same_colour g c0 k') (same_colour g c0 k).
  Proof. intros k k' Hle i j _ _. now apply same_colour_le_all. Qed.

  (** [same_colour] is decidable (used only to count colour classes). *)
  Lemma same_colour_dec : forall k i j,
    {same_colour g c0 k i j} + {~ same_colour g c0 k i j}.
  Proof.
    induction k as [| k IH]; intros i j.
    - simpl. apply (list_eq_dec Nat.eq_dec).
    - destruct (IH i j) as [H1 | H1].
      + destruct (reorder_dec (same_colour g c0 k) IH (same_colour_sym_all k)
                    (same_colour_trans_all k) (neighbours g i) (neighbours g j))
          as [H2 | H2].
        * left. now apply same_colour_S.
        * right. intros [_ H]. exact (H2 H).
      + right. intros H. exact (H1 (proj1 H)).
  Defined.

End Laws.

(** [CR g k] is an equivalence relation on the vertices. *)
Theorem CR_equiv : forall g k, equiv_on (num_vertices g) (CR g k).
Proof.
  intros g k. repeat split.
  - intros i _. apply same_colour_refl_all.
  - intros i j _ _. apply same_colour_sym_all.
  - intros i j l _ _ _. apply same_colour_trans_all.
Qed.

(** Each round of [CR] refines every earlier one. *)
Theorem CR_refines_le : forall g k k',
  k <= k' -> sub_on (num_vertices g) (CR g k') (CR g k).
Proof. intros g k k'. apply same_colour_refines_le. Qed.

(** Round 0 of the structural notion relates all pairs. *)
Theorem CR_0 : forall g i j, CR g 0 i j.
Proof. reflexivity. Qed.

(** Round 1 of the structural notion is exactly equal degree. This
    holds for all [i], [j], in range or not. *)
Theorem CR_1_degree : forall g i j,
  CR g 1 i j <-> degree g i = degree g j.
Proof.
  intros g i j. unfold CR, degree. rewrite same_colour_S. split.
  - intros [_ H]. exact (reorder_length _ _ _ _ _ H).
  - intros H. split; [reflexivity |]. exists (neighbours g j).
    split; [reflexivity |]. apply Forall2_all_in; [exact H |].
    intros. reflexivity.
Qed.

(** On a graph where all vertices have the same degree, every pair of
    vertices is [CR]-similar in every round. *)
Theorem CR_regular : forall g,
  (forall i j, i < num_vertices g -> j < num_vertices g ->
     degree g i = degree g j) ->
  forall k i j, i < num_vertices g -> j < num_vertices g -> CR g k i j.
Proof.
  intros g Hdeg k. unfold CR.
  induction k as [| k IH]; intros i j Hi Hj; [reflexivity |].
  apply same_colour_S. split; [now apply IH |].
  exists (neighbours g j). split; [reflexivity |].
  apply Forall2_all_in; [exact (Hdeg i j Hi Hj) |].
  intros x y Hx Hy. apply IH; eapply neighbours_lt; eassumption.
Qed.

(* ================================================================= *)
(** ** Stability persists *)

Theorem stable_at_succ : forall g c0 k,
  stable_at g c0 k -> stable_at g c0 (S k).
Proof.
  intros g c0 k H i j Hi Hj. split; [| apply same_colour_refines].
  intros Hk. pose proof Hk as Hk'. apply same_colour_S in Hk' as [_ Hr].
  apply same_colour_S. split; [exact Hk |].
  revert Hr. apply reorder_impl_in. intros x y Hx Hy.
  apply H; eapply neighbours_lt; eassumption.
Qed.

Lemma stable_at_mono : forall g c0 k k',
  stable_at g c0 k -> k <= k' -> stable_at g c0 k'.
Proof.
  intros g c0 k k' H Hle. induction Hle; [exact H |].
  now apply stable_at_succ.
Qed.

Theorem stable_at_le : forall g c0 k k',
  stable_at g c0 k -> k <= k' ->
  forall i j, i < num_vertices g -> j < num_vertices g ->
    (same_colour g c0 k i j <-> same_colour g c0 k' i j).
Proof.
  intros g c0 k k' H Hle i j Hi Hj. induction Hle as [| k' Hle IH]; [reflexivity |].
  rewrite IH. exact (stable_at_mono g c0 k k' H Hle i j Hi Hj).
Qed.

(* ================================================================= *)
(** ** Counting colour classes *)

(** [same_colour] as a boolean, through [same_colour_dec]. *)
Definition same_colour_eqb (g : graph) (c0 : nat -> list nat) (k : nat)
  (i j : nat) : bool :=
  if same_colour_dec g c0 k i j then true else false.

Lemma same_colour_eqb_iff : forall g c0 k i j,
  same_colour_eqb g c0 k i j = true <-> same_colour g c0 k i j.
Proof.
  intros g c0 k i j. unfold same_colour_eqb.
  destruct (same_colour_dec g c0 k i j); split; congruence || tauto.
Qed.

(** The number of colour classes after [k] rounds: one representative
    per class ([Lists.firsts]). *)
Definition num_classes (g : graph) (c0 : nat -> list nat) (k : nat) : nat :=
  length (firsts (same_colour_eqb g c0 k) (num_vertices g)).

Lemma num_classes_le_n : forall g c0 k, num_classes g c0 k <= num_vertices g.
Proof. intros. apply firsts_length_le. Qed.

Lemma num_classes_mono : forall g c0 k,
  num_classes g c0 k <= num_classes g c0 (S k).
Proof.
  intros g c0 k. apply firsts_length_mono. intros i j _ _ H.
  apply same_colour_eqb_iff in H. apply same_colour_eqb_iff.
  exact (proj1 H).
Qed.

(** A round that adds no colour class is stable. *)
Theorem stable_at_classes : forall g c0 k,
  num_classes g c0 (S k) <= num_classes g c0 k -> stable_at g c0 k.
Proof.
  intros g c0 k Hlen i j Hi Hj.
  split; [| apply same_colour_refines]. intros H.
  apply same_colour_eqb_iff.
  apply (firsts_same_length (num_vertices g) (same_colour_eqb g c0 k));
    try exact Hlen; try assumption.
  - intros a _. apply same_colour_eqb_iff, same_colour_refl_all.
  - intros a b _ _ E. apply same_colour_eqb_iff in E.
    apply same_colour_eqb_iff. now apply same_colour_sym_all.
  - intros a b c _ _ _ E1 E2. apply same_colour_eqb_iff in E1, E2.
    apply same_colour_eqb_iff. exact (same_colour_trans_all _ _ _ _ _ _ E1 E2).
  - intros a b _ _ E. apply same_colour_eqb_iff in E.
    apply same_colour_eqb_iff. now apply same_colour_sym_all.
  - intros a b c _ _ _ E1 E2. apply same_colour_eqb_iff in E1, E2.
    apply same_colour_eqb_iff. exact (same_colour_trans_all _ _ _ _ _ _ E1 E2).
  - intros a b _ _ E. apply same_colour_eqb_iff in E.
    apply same_colour_eqb_iff. exact (proj1 E).
  - now apply same_colour_eqb_iff.
Qed.

(** Before round [k], some round was stable, or there are at least [k]
    colour classes after [k] rounds. *)
Lemma stable_or_classes : forall g c0 k,
  (exists r, r < k /\ stable_at g c0 r) \/ k <= num_classes g c0 k.
Proof.
  intros g c0 k. induction k as [| k IH]; [right; lia |].
  destruct IH as [(r & Hr & Hs) | Hk].
  - left. exists r. split; [lia | exact Hs].
  - destruct (le_dec (num_classes g c0 (S k)) (num_classes g c0 k)) as [Hle | Hlt].
    + left. exists k. split; [lia |]. now apply stable_at_classes.
    + right. lia.
Qed.

(** Round [n] is stable: a round that is not stable adds a colour
    class, and there are at most [n] classes. *)
Theorem stable_at_n : forall g c0, stable_at g c0 (num_vertices g).
Proof.
  intros g c0. destruct (stable_or_classes g c0 (num_vertices g))
    as [(r & Hr & Hs) | Hn].
  - apply (stable_at_mono g c0 r); [exact Hs | lia].
  - apply stable_at_classes.
    pose proof (num_classes_le_n g c0 (S (num_vertices g))). lia.
Qed.

(* ================================================================= *)
(** ** The stable colouring *)

Theorem same_colour_inf_iff_n : forall g c0 i j,
  i < num_vertices g -> j < num_vertices g ->
  (same_colour_inf g c0 i j <-> same_colour g c0 (num_vertices g) i j).
Proof.
  intros g c0 i j Hi Hj. split.
  - intros (k & Hs & Hk).
    destruct (le_ge_dec k (num_vertices g)) as [Hle | Hge].
    + now apply (stable_at_le g c0 k).
    + exact (same_colour_le_all g c0 _ _ Hge i j Hk).
  - intros H. exists (num_vertices g). split; [apply stable_at_n | exact H].
Qed.

Theorem CR_inf_equiv : forall g, equiv_on (num_vertices g) (CR_inf g).
Proof.
  intros g. unfold CR_inf. repeat split.
  - intros i Hi. apply same_colour_inf_iff_n; [exact Hi | exact Hi |].
    apply same_colour_refl_all.
  - intros i j Hi Hj H. apply same_colour_inf_iff_n in H; [| exact Hi | exact Hj].
    apply same_colour_inf_iff_n; [exact Hj | exact Hi |].
    now apply same_colour_sym_all.
  - intros i j l Hi Hj Hl H1 H2.
    apply same_colour_inf_iff_n in H1; [| exact Hi | exact Hj].
    apply same_colour_inf_iff_n in H2; [| exact Hj | exact Hl].
    apply same_colour_inf_iff_n; [exact Hi | exact Hl |].
    exact (same_colour_trans_all _ _ _ _ _ _ H1 H2).
Qed.

(** The stable notion refines [CR] in every round. *)
Theorem CR_inf_sub_CR : forall g k,
  sub_on (num_vertices g) (CR_inf g) (CR g k).
Proof.
  intros g k i j Hi Hj (r & Hs & Hr). unfold CR.
  destruct (le_ge_dec k r) as [Hle | Hge].
  - exact (same_colour_le_all g _ _ _ Hle i j Hr).
  - now apply (stable_at_le g _ r k Hs Hge).
Qed.
