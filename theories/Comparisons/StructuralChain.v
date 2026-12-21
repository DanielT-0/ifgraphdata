(** * StructuralChain

    The structural notions against each other: equality, same
    neighbours, automorphisms, the stable colouring and the rounds of
    colour refinement, each inside the next. That every step is strict
    is in [StructuralChainStrict].

    Part A holds the trusted definitions that the statements of this
    file use and that no earlier file defines:
    - relations: [same_nbrs], [is_automorphism], [Aut].
    Part B is proved. *)

From Stdlib Require Import Arith List Lia Permutation.
From IFGraphData.Core Require Import Graph Similarity.
From IFGraphData.StructuralNotions Require Import Structural.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(* ================================================================= *)
(** ** Relations *)

(** Inputs: [g]: graph; [i], [j]: vertices (via [rel]). [i] and [j]
    have the same neighbours apart from each other:
    N(i) without [j] equals N(j) without [i]. *)
Definition same_nbrs (g : graph) : rel := fun i j =>
  forall v, v < num_vertices g ->
    ((adj g i v = true /\ v <> j) <-> (adj g j v = true /\ v <> i)).

(** Inputs: [g]: graph; [phi]: map on vertices. [phi] is an
    automorphism of [g]: a bijection of the vertices [0 .. n-1] that
    preserves adjacency. Attributes are ignored. Values outside the
    range don't matter. *)
Definition is_automorphism (g : graph) (phi : nat -> nat) : Prop :=
  let n := num_vertices g in
  (forall i, i < n -> phi i < n) /\
  (forall i j, i < n -> j < n -> phi i = phi j -> i = j) /\
  (forall j, j < n -> exists i, i < n /\ phi i = j) /\
  (forall i j, i < n -> j < n -> adj g (phi i) (phi j) = adj g i j).

(** Inputs: [g]: graph; [i], [j]: vertices (via [rel]). Structural
    automorphic equivalence: some automorphism maps [i] to [j]. *)
Definition Aut (g : graph) : rel :=
  fun i j => exists phi, is_automorphism g phi /\ phi i = j.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* Imported only after Part A: an untrusted file in scope while the
   trusted definitions are read could shadow a name or a notation. *)
From IFGraphData.StructuralNotions Require Import CRLists CRSpec.

(* ================================================================= *)
(** ** Automorphisms *)

(** The inverse, as a computable search over [seq 0 n]. *)
Definition inv_aut (g : graph) (phi : nat -> nat) (j : nat) : nat :=
  match find (fun i => phi i =? j) (seq 0 (num_vertices g)) with
  | Some i => i
  | None => 0
  end.

Lemma inv_aut_spec : forall g phi j,
  is_automorphism g phi -> j < num_vertices g ->
  inv_aut g phi j < num_vertices g /\ phi (inv_aut g phi j) = j.
Proof.
  intros g phi j (_ & _ & Hs & _) Hj. unfold inv_aut.
  destruct (find (fun i => phi i =? j) (seq 0 (num_vertices g))) as [i |] eqn:E.
  - apply find_some in E as [Hin Heq]. apply in_seq in Hin.
    apply Nat.eqb_eq in Heq. split; [lia | exact Heq].
  - exfalso. destruct (Hs j Hj) as (i & Hi & Hphi).
    assert (Hin : In i (seq 0 (num_vertices g))) by (apply in_seq; lia).
    pose proof (find_none _ _ E i Hin) as H. simpl in H.
    rewrite Hphi, Nat.eqb_refl in H. discriminate.
Qed.

Lemma inv_aut_left : forall g phi i,
  is_automorphism g phi -> i < num_vertices g ->
  inv_aut g phi (phi i) = i.
Proof.
  intros g phi i Haut Hi. pose proof Haut as (Hr & Hinj & _).
  destruct (inv_aut_spec g phi (phi i) Haut (Hr i Hi)) as [H1 H2].
  apply Hinj; auto.
Qed.

Lemma inv_automorphism : forall g phi,
  is_automorphism g phi -> is_automorphism g (inv_aut g phi).
Proof.
  intros g phi Haut. pose proof Haut as (Hr & Hinj & Hs & Ha).
  repeat split.
  - intros j Hj. now apply inv_aut_spec.
  - intros a b Ha' Hb E.
    destruct (inv_aut_spec g phi a Haut Ha') as [_ Ea].
    destruct (inv_aut_spec g phi b Haut Hb) as [_ Eb].
    rewrite <- Ea, <- Eb, E. reflexivity.
  - intros i Hi. exists (phi i). split; [now apply Hr |].
    now apply inv_aut_left.
  - intros a b Ha' Hb.
    destruct (inv_aut_spec g phi a Haut Ha') as [La Ea].
    destruct (inv_aut_spec g phi b Haut Hb) as [Lb Eb].
    rewrite <- (Ha _ _ La Lb), Ea, Eb. reflexivity.
Qed.

(** The image of a vertex is a vertex. *)
Lemma Aut_bounded : forall g i j,
  i < num_vertices g -> Aut g i j -> j < num_vertices g.
Proof.
  intros g i j Hi (phi & (Hr & _) & <-). auto.
Qed.

Lemma Aut_sym : forall g, sym_on (num_vertices g) (Aut g).
Proof.
  intros g i j Hi _ (phi & Haut & <-).
  exists (inv_aut g phi). split; [now apply inv_automorphism |].
  now apply inv_aut_left.
Qed.

(** A map that is injective on the members of a list keeps it
    duplicate-free. *)
Lemma NoDup_map_inj_on : forall (f : nat -> nat) l,
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros f l Hinj Hnd. induction Hnd as [| x l Hx Hnd IH]; simpl.
  - constructor.
  - constructor.
    + intros Hin. apply in_map_iff in Hin as (y & Hy & Hyl).
      assert (y = x) by (apply Hinj; simpl; auto). subst. contradiction.
    + apply IH. intros a b Ha Hb. apply Hinj; simpl; auto.
Qed.

(** An automorphism maps the neighbours of [i] onto the neighbours of
    [phi i]. *)
Lemma aut_neighbours : forall g phi i,
  is_automorphism g phi -> i < num_vertices g ->
  Permutation (neighbours g (phi i)) (map phi (neighbours g i)).
Proof.
  intros g phi i Haut Hi. pose proof Haut as (Hr & Hinj & Hs & Ha).
  apply NoDup_Permutation.
  - apply neighbours_NoDup.
  - apply NoDup_map_inj_on; [| apply neighbours_NoDup].
    intros x y Hx Hy. apply in_neighbours_iff in Hx, Hy.
    apply Hinj; tauto.
  - intros x. rewrite in_neighbours_iff, in_map_iff. split.
    + intros [Hx Hadj]. destruct (Hs x Hx) as (y & Hy & <-).
      exists y. split; [reflexivity |]. apply in_neighbours_iff.
      split; [exact Hy |]. now rewrite <- (Ha i y Hi Hy).
    + intros (y & <- & Hin). apply in_neighbours_iff in Hin as [Hy Hadj].
      split; [now apply Hr |]. now rewrite (Ha i y Hi Hy).
Qed.

(* ================================================================= *)
(** ** Swapping two vertices *)

(** The map that exchanges [i] and [j] and fixes every other vertex. *)
Definition swap (i j : nat) : nat -> nat :=
  fun v => if v =? i then j else if v =? j then i else v.

Lemma swap_l : forall i j, swap i j i = j.
Proof. intros i j. unfold swap. now rewrite Nat.eqb_refl. Qed.

Lemma swap_r : forall i j, swap i j j = i.
Proof.
  intros i j. unfold swap. destruct (Nat.eqb_spec j i); [congruence |].
  now rewrite Nat.eqb_refl.
Qed.

Lemma swap_other : forall i j v, v <> i -> v <> j -> swap i j v = v.
Proof.
  intros i j v Hi Hj. unfold swap.
  destruct (Nat.eqb_spec v i), (Nat.eqb_spec v j); congruence.
Qed.

Lemma swap_involutive : forall i j v, swap i j (swap i j v) = v.
Proof.
  intros i j v. unfold swap.
  destruct (Nat.eqb_spec v i), (Nat.eqb_spec v j), (Nat.eqb_spec j i),
           (Nat.eqb_spec i j); subst;
    rewrite ?Nat.eqb_refl; try reflexivity;
    repeat match goal with
           | |- context [?a =? ?b] => destruct (Nat.eqb_spec a b)
           end; congruence.
Qed.

Lemma swap_lt : forall n i j v, i < n -> j < n -> v < n -> swap i j v < n.
Proof.
  intros n i j v Hi Hj Hv. unfold swap.
  destruct (v =? i), (v =? j); assumption.
Qed.

(** A swap of two vertices that preserves adjacency is an automorphism. *)
Lemma swap_automorphism : forall g i j,
  i < num_vertices g -> j < num_vertices g ->
  (forall a b, a < num_vertices g -> b < num_vertices g ->
     adj g (swap i j a) (swap i j b) = adj g a b) ->
  is_automorphism g (swap i j).
Proof.
  intros g i j Hi Hj Hadj. repeat split.
  - intros v Hv. now apply swap_lt.
  - intros a b _ _ E. rewrite <- (swap_involutive i j a), <- (swap_involutive i j b).
    now rewrite E.
  - intros v Hv. exists (swap i j v). split; [now apply swap_lt |].
    apply swap_involutive.
  - exact Hadj.
Qed.

(* ================================================================= *)
(** ** The chain *)

Lemma eq_sub_same_nbrs : forall g,
  sub_on (num_vertices g) (@eq nat) (same_nbrs g).
Proof. intros g i j _ _ <- v _. tauto. Qed.

(** Under [same_nbrs], [i] and [j] see every third vertex alike, and
    neither has a self-loop unless [i = j]. *)
Lemma same_nbrs_other : forall g i j v,
  same_nbrs g i j -> v < num_vertices g -> v <> i -> v <> j ->
  adj g i v = adj g j v.
Proof.
  intros g i j v H Hv Hi Hj. specialize (H v Hv).
  destruct (adj g i v), (adj g j v); try reflexivity; exfalso.
  - destruct (proj1 H (conj eq_refl Hj)). discriminate.
  - destruct (proj2 H (conj eq_refl Hi)). discriminate.
Qed.

Lemma same_nbrs_loops : forall g i j,
  same_nbrs g i j -> i < num_vertices g -> j < num_vertices g -> i <> j ->
  adj g i i = false /\ adj g j j = false.
Proof.
  intros g i j H Hi Hj Hij. split.
  - destruct (adj g i i) eqn:E; [| reflexivity].
    destruct (proj1 (H i Hi) (conj E Hij)). contradiction.
  - destruct (adj g j j) eqn:E; [| reflexivity].
    destruct (proj2 (H j Hj) (conj E (not_eq_sym Hij))). contradiction.
Qed.

Lemma same_nbrs_swap_adj : forall g i j,
  same_nbrs g i j -> i < num_vertices g -> j < num_vertices g ->
  forall a b, a < num_vertices g -> b < num_vertices g ->
    adj g (swap i j a) (swap i j b) = adj g a b.
Proof.
  intros g i j H Hi Hj a b Ha Hb.
  destruct (Nat.eq_dec i j) as [<- | Hij].
  { unfold swap. destruct (a =? i) eqn:E1, (b =? i) eqn:E2;
      try apply Nat.eqb_eq in E1; try apply Nat.eqb_eq in E2; subst; reflexivity. }
  destruct (same_nbrs_loops g i j H Hi Hj Hij) as [Li Lj].
  destruct (Nat.eq_dec a i) as [-> | Hai];
    [rewrite swap_l | destruct (Nat.eq_dec a j) as [-> | Haj];
                      [rewrite swap_r | rewrite (swap_other i j a Hai Haj)]];
  (destruct (Nat.eq_dec b i) as [-> | Hbi];
    [rewrite swap_l | destruct (Nat.eq_dec b j) as [-> | Hbj];
                      [rewrite swap_r | rewrite (swap_other i j b Hbi Hbj)]]);
  first [ reflexivity | congruence | apply adj_sym
        | apply (same_nbrs_other g i j); assumption
        | symmetry; apply (same_nbrs_other g i j); assumption
        | rewrite (adj_sym g a i), (adj_sym g a j);
          first [ apply (same_nbrs_other g i j); assumption
                | symmetry; apply (same_nbrs_other g i j); assumption ] ].
Qed.

Lemma same_nbrs_sub_Aut : forall g,
  sub_on (num_vertices g) (same_nbrs g) (Aut g).
Proof.
  intros g i j Hi Hj H. exists (swap i j). split; [| apply swap_l].
  apply swap_automorphism; [exact Hi | exact Hj |].
  now apply same_nbrs_swap_adj.
Qed.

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

Lemma Aut_sub_CR_inf : forall g,
  sub_on (num_vertices g) (Aut g) (CR_inf g).
Proof.
  intros g i j Hi Hj H. exists (num_vertices g).
  split; [apply stable_at_n | exact (Aut_sub_CR g _ i j Hi Hj H)].
Qed.

(** Equality, same neighbours, automorphisms, the stable colouring
    and the rounds of colour refinement, each inside the next. *)
Theorem structural_chain : forall g k,
  let n := num_vertices g in
  sub_on n (@eq nat) (same_nbrs g) /\
  sub_on n (same_nbrs g) (Aut g) /\
  sub_on n (Aut g) (CR_inf g) /\
  sub_on n (CR_inf g) (CR g (S k)) /\
  sub_on n (CR g (S k)) (CR g k) /\
  (forall i j, CR g 0 i j).
Proof.
  intros g k n.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - apply eq_sub_same_nbrs.
  - apply same_nbrs_sub_Aut.
  - apply Aut_sub_CR_inf.
  - apply CR_inf_sub_CR.
  - apply CR_refines_le. lia.
  - intros i j. apply CR_0.
Qed.
