(** * CRRelation

    Colour refinement (1-WL) as a relation (thesis Ch. 5). It
    formalises Kiefer's recursive definition (Def. 2.1: a vertex's new
    colour is its old colour together with the multiset of its
    neighbours' colours) in counting form, without colour names: two
    vertices are similar after [k+1] rounds iff they are similar after
    [k] rounds and have equally many neighbours in every class.

    Part A holds the trusted definitions: [crfrom_relb], a boolean
    recursion on the number of rounds, parametric in the initial
    colouring [c0], and the structural notion [CR] (uniform initial
    colour). [crfrom_relb] uses the trusted list functions [count] and
    [list_eqb] of [Lists].

    Part B is proved: the same recursion as a [Prop], [CRfrom], with
    the counting predicate [card]; [crfrom_relb_iff] says the two agree.
    [CRfrom] is an equivalence relation that gets finer with every
    round, and so is [CR].

    The second formalisation, colour refinement computed as a
    colouring, is in [CRColouring]; [cr_colouring_agrees] there proves
    the two equal. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Lists.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** Inputs: [g]: graph; [c0]: initial colouring; [k]: number of
    rounds; [i], [j]: vertices. [crfrom_relb g c0 k i j] is [true] iff
    [i] and [j] are similar after [k] rounds. Round 0: equal initial
    colours. Round k+1: similar in round k and, for every vertex [v],
    equally many neighbours that are k-similar to [v]. *)
Fixpoint crfrom_relb (g : graph) (c0 : nat -> list nat) (k : nat) (i j : nat)
  : bool :=
  match k with
  | 0 => list_eqb (c0 i) (c0 j)
  | S k' =>
      crfrom_relb g c0 k' i j &&
      forallb (fun v =>
        count (fun u => crfrom_relb g c0 k' u v) (neighbours g i) =?
        count (fun u => crfrom_relb g c0 k' u v) (neighbours g j))
        (seq 0 (num_vertices g))
  end.

(** Inputs: [g]: graph; [k]: number of rounds. The structural notion:
    all vertices start with the same colour. *)
Definition CR (g : graph) (k : nat) : rel :=
  fun i j => crfrom_relb g (fun _ => []) k i j = true.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** The same recursion as a [Prop] *)

(** [card P l m]: exactly [m] elements of the list [l] satisfy [P]. *)
Inductive card (P : nat -> Prop) : list nat -> nat -> Prop :=
| card_nil : card P [] 0
| card_in  : forall x l m,   P x -> card P l m -> card P (x :: l) (S m)
| card_out : forall x l m, ~ P x -> card P l m -> card P (x :: l) m.

(** [CRfrom g c0 k i j]: the clauses of [crfrom_relb], with [card] for
    the counts. *)
Fixpoint CRfrom (g : graph) (c0 : nat -> list nat) (k : nat) (i j : nat) : Prop :=
  match k with
  | 0    => c0 i = c0 j
  | S k' => CRfrom g c0 k' i j /\
      forall v, v < num_vertices g -> exists m,
        card (fun u => CRfrom g c0 k' u v) (neighbours g i) m /\
        card (fun u => CRfrom g c0 k' u v) (neighbours g j) m
  end.

(* ================================================================= *)
(** ** The counting predicate *)

(** [card] is functional: a list has one count. *)
Lemma card_fun : forall P l m m',
  card P l m -> card P l m' -> m = m'.
Proof.
  intros P l m m' H. revert m'.
  induction H as [| x l m HP _ IH | x l m HP _ IH]; intros m' H';
    inversion H'; subst; auto; contradiction.
Qed.

(** If a boolean [p] reflects [P] on the elements of [l], then the
    boolean count is the count. *)
Lemma card_count : forall (P : nat -> Prop) (p : nat -> bool) l,
  (forall x, In x l -> (p x = true <-> P x)) -> card P l (count p l).
Proof.
  intros P p l. unfold count. induction l as [| x l IH]; intros H; simpl.
  - constructor.
  - assert (IH' : card P l (length (filter p l)))
      by (apply IH; intros y Hy; apply H; now right).
    destruct (p x) eqn:E; simpl.
    + apply card_in; [| exact IH']. apply H; [now left | exact E].
    + apply card_out; [| exact IH']. intros HP.
      apply H in HP; [congruence | now left].
Qed.

Lemma card_count_iff : forall (P : nat -> Prop) (p : nat -> bool) l m,
  (forall x, In x l -> (p x = true <-> P x)) ->
  (card P l m <-> count p l = m).
Proof.
  intros P p l m H. split.
  - intros Hc. exact (card_fun P l _ _ (card_count P p l H) Hc).
  - intros <-. exact (card_count P p l H).
Qed.

(* ================================================================= *)
(** ** [crfrom_relb] and [CRfrom] agree *)

Theorem crfrom_relb_iff : forall g c0 k i j,
  crfrom_relb g c0 k i j = true <-> CRfrom g c0 k i j.
Proof.
  intros g c0 k. induction k as [| k IH]; intros i j.
  - simpl. apply list_eqb_true_iff.
  - cbn [crfrom_relb CRfrom]. rewrite andb_true_iff, forallb_forall, IH.
    assert (Hcard : forall v l m,
      card (fun u => CRfrom g c0 k u v) l m
      <-> count (fun u => crfrom_relb g c0 k u v) l = m).
    { intros v l m. apply card_count_iff. intros x _. apply IH. }
    split; intros [H1 H2]; (split; [exact H1 |]).
    + intros v Hv.
      exists (count (fun u => crfrom_relb g c0 k u v) (neighbours g i)).
      rewrite !Hcard. split; [reflexivity |].
      symmetry. apply Nat.eqb_eq. apply H2. apply in_seq. lia.
    + intros v Hv. apply in_seq in Hv.
      destruct (H2 v) as (m & Hi & Hj); [lia |].
      apply Hcard in Hi, Hj. apply Nat.eqb_eq. congruence.
Qed.

Corollary CR_iff : forall g k i j,
  CR g k i j <-> CRfrom g (fun _ => []) k i j.
Proof. intros g k i j. apply crfrom_relb_iff. Qed.

(* ================================================================= *)
(** ** Properties of [CRfrom], for any initial colouring *)

Section Properties.
  Variable g : graph.
  Variable c0 : nat -> list nat.

  (** The three laws hold for all vertices, in range or not. *)

  Lemma CRfrom_refl_all : forall k i, CRfrom g c0 k i i.
  Proof.
    induction k as [| k IH]; intros i; simpl.
    - reflexivity.
    - split; [apply IH |]. intros v _.
      exists (count (fun u => crfrom_relb g c0 k u v) (neighbours g i)).
      assert (H : card (fun u => CRfrom g c0 k u v) (neighbours g i)
                    (count (fun u => crfrom_relb g c0 k u v) (neighbours g i)))
        by (apply card_count; intros x _; apply crfrom_relb_iff).
      split; exact H.
  Qed.

  Lemma CRfrom_sym_all : forall k i j, CRfrom g c0 k i j -> CRfrom g c0 k j i.
  Proof.
    induction k as [| k IH]; intros i j; simpl.
    - intros H. now symmetry.
    - intros [H1 H2]. split; [now apply IH |].
      intros v Hv. destruct (H2 v Hv) as (m & Hi & Hj). now exists m.
  Qed.

  Lemma CRfrom_trans_all : forall k i j l,
    CRfrom g c0 k i j -> CRfrom g c0 k j l -> CRfrom g c0 k i l.
  Proof.
    induction k as [| k IH]; intros i j l; simpl.
    - intros H1 H2. now rewrite H1.
    - intros [H1 H2] [H3 H4]. split; [exact (IH i j l H1 H3) |].
      intros v Hv.
      destruct (H2 v Hv) as (m & Hi & Hj).
      destruct (H4 v Hv) as (m' & Hj' & Hl).
      exists m. split; [exact Hi |].
      now rewrite (card_fun _ _ _ _ Hj Hj').
  Qed.

  (** [CRfrom] is an equivalence relation on the vertices. *)

  Theorem CRfrom_refl : forall k, refl_on (num_vertices g) (CRfrom g c0 k).
  Proof. intros k i _. apply CRfrom_refl_all. Qed.

  Theorem CRfrom_sym : forall k, sym_on (num_vertices g) (CRfrom g c0 k).
  Proof. intros k i j _ _. apply CRfrom_sym_all. Qed.

  Theorem CRfrom_trans : forall k, trans_on (num_vertices g) (CRfrom g c0 k).
  Proof. intros k i j l _ _ _. apply CRfrom_trans_all. Qed.

  (** Each round refines the previous one. *)
  Theorem CRfrom_refines : forall k,
    sub_on (num_vertices g) (CRfrom g c0 (S k)) (CRfrom g c0 k).
  Proof. intros k i j _ _ H. exact (proj1 H). Qed.

  Theorem CRfrom_refines_le : forall k k',
    k <= k' -> sub_on (num_vertices g) (CRfrom g c0 k') (CRfrom g c0 k).
  Proof.
    intros k k' Hle. induction Hle as [| k' _ IH].
    - apply sub_on_refl.
    - exact (sub_on_trans _ _ _ _ (CRfrom_refines k') IH).
  Qed.

  (** Similar vertices have the same initial colour. *)
  Theorem CRfrom_init : forall k i j, CRfrom g c0 k i j -> c0 i = c0 j.
  Proof.
    induction k as [| k IH]; intros i j H.
    - exact H.
    - exact (IH i j (proj1 H)).
  Qed.

End Properties.

(** [CR g k] is an equivalence relation on the vertices. *)
Theorem CR_equiv : forall g k, equiv_on (num_vertices g) (CR g k).
Proof.
  intros g k. repeat split.
  - intros i Hi. apply CR_iff, CRfrom_refl, Hi.
  - intros i j Hi Hj H. apply CR_iff. apply CR_iff in H.
    exact (CRfrom_sym g _ k i j Hi Hj H).
  - intros i j l Hi Hj Hl H1 H2. apply CR_iff. apply CR_iff in H1, H2.
    exact (CRfrom_trans g _ k i j l Hi Hj Hl H1 H2).
Qed.

(** Each round of [CR] refines every earlier one. *)
Theorem CR_refines_le : forall g k k',
  k <= k' -> sub_on (num_vertices g) (CR g k') (CR g k).
Proof.
  intros g k k' Hle i j Hi Hj H. apply CR_iff. apply CR_iff in H.
  exact (CRfrom_refines_le g _ k k' Hle i j Hi Hj H).
Qed.

(** Round 0 of the structural notion relates all pairs. *)
Theorem CR_0 : forall g i j, CR g 0 i j.
Proof. reflexivity. Qed.

(** If every element satisfies [P], the count is the length. *)
Lemma card_all : forall (P : nat -> Prop) l m,
  (forall x, P x) -> (card P l m <-> m = length l).
Proof.
  intros P l m HP.
  rewrite (card_count_iff P (fun _ => true) l m)
    by (intros x _; split; auto).
  unfold count.
  assert (E : filter (fun _ : nat => true) l = l)
    by (induction l as [| x l IH]; simpl; congruence).
  rewrite E. split; congruence.
Qed.

(** Round 1 of the structural notion is exactly equal degree. This
    holds for all [i], [j], in range or not: without vertices every
    degree is 0. *)
Theorem CR_1_degree : forall g i j,
  CR g 1 i j <-> degree g i = degree g j.
Proof.
  intros g i j. rewrite CR_iff. unfold degree. cbn [CRfrom]. split.
  - intros [_ H]. destruct (num_vertices g) as [| n] eqn:En.
    + unfold neighbours. rewrite En. reflexivity.
    + destruct (H 0) as (m & Hi & Hj); [lia |].
      apply card_all in Hi; [| reflexivity].
      apply card_all in Hj; [| reflexivity]. congruence.
  - intros H. split; [reflexivity |]. intros v _.
    exists (length (neighbours g i)).
    split; apply card_all; auto.
Qed.

(* ================================================================= *)
(** ** More on the counting predicate *)

(** [card] only depends on [P] on the members of the list. *)
Lemma card_ext_in : forall (P Q : nat -> Prop) l m,
  (forall x, In x l -> (P x <-> Q x)) -> card P l m -> card Q l m.
Proof.
  intros P Q l m H Hc.
  induction Hc as [| x l m HP _ IH | x l m HP _ IH].
  - constructor.
  - apply card_in; [apply H; [now left | exact HP] |].
    apply IH. intros y Hy. apply H. now right.
  - apply card_out; [intros HQ; apply HP, H; [now left | exact HQ] |].
    apply IH. intros y Hy. apply H. now right.
Qed.

(** Counting over a mapped list is counting the composed predicate. *)
Lemma card_map : forall (P : nat -> Prop) (phi : nat -> nat) l m,
  card P (map phi l) m <-> card (fun u => P (phi u)) l m.
Proof.
  intros P phi l. induction l as [| x l IH]; intros m; simpl; split; intros H.
  - inversion H. constructor.
  - inversion H. constructor.
  - inversion H; subst.
    + apply card_in; [assumption | now apply IH].
    + apply card_out; [assumption | now apply IH].
  - inversion H; subst.
    + apply card_in; [assumption | now apply IH].
    + apply card_out; [assumption | now apply IH].
Qed.

(** If [P] holds on every member, the count is the length
    (generalises [card_all]). *)
Lemma card_all_in : forall (P : nat -> Prop) l m,
  (forall x, In x l -> P x) -> (card P l m <-> m = length l).
Proof.
  intros P l m HP.
  rewrite (card_count_iff P (fun _ => true) l m)
    by (intros x Hx; split; auto).
  unfold count. clear HP.
  assert (E : filter (fun _ : nat => true) l = l)
    by (induction l as [| x l IH]; simpl; congruence).
  rewrite E. split; congruence.
Qed.

(* ================================================================= *)
(** ** Regular graphs *)

(** On a graph where all vertices have the same degree, every pair of
    vertices is [CR]-similar in every round. *)
Theorem CR_regular : forall g,
  (forall i j, i < num_vertices g -> j < num_vertices g ->
     degree g i = degree g j) ->
  forall k i j, i < num_vertices g -> j < num_vertices g -> CR g k i j.
Proof.
  intros g Hdeg k i j Hi Hj. apply CR_iff. revert i j Hi Hj.
  induction k as [| k IH]; intros i j Hi Hj.
  - reflexivity.
  - cbn [CRfrom]. split; [now apply IH |]. intros v Hv.
    exists (degree g i).
    assert (Hn : forall w, card (fun u => CRfrom g (fun _ => []) k u v)
                              (neighbours g w) (degree g w)).
    { intros w. apply card_all_in; [| reflexivity].
      intros u Hu. apply in_neighbours_iff in Hu as [Hu _]. now apply IH. }
    split; [apply Hn |]. rewrite (Hdeg i j Hi Hj). apply Hn.
Qed.
