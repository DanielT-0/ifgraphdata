(** * StructuralChain

    The structural notions against each other: equality, same
    neighbours, automorphisms, the stable colouring and the rounds of
    colour refinement, each inside the next, and every step strict.

    Part A holds the trusted definitions that the statements of this
    file use and that no earlier file defines:
    - relations: [same_nbrs], [is_automorphism], [Aut].
    Part B is proved. *)

From Stdlib Require Import Arith Bool List Lia Permutation.
Import ListNotations.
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

(* ================================================================= *)
(** ** Every round can split a pair: paths

    The path [0 - 1 - ... - (m-1)]. After [r] rounds a vertex's colour
    tells its distance to the nearer end, capped at [r]. *)

Definition path_graph (m : nat) : graph :=
  {| dim := 0; vertex_attrs := repeat [] m;
     edges := map (fun v => (v, S v)) (seq 0 (m - 1)) |}.

Lemma num_vertices_path : forall m, num_vertices (path_graph m) = m.
Proof. intros m. unfold num_vertices. simpl. apply repeat_length. Qed.

Lemma adj_path : forall m x y,
  adj (path_graph m) x y = true <-> (y = S x \/ x = S y) /\ x < m /\ y < m.
Proof.
  intros m x y. rewrite adj_iff. simpl. rewrite !in_map_iff. split.
  - intros [(v & E & Hv) | (v & E & Hv)]; injection E as <- <-;
      apply in_seq in Hv; lia.
  - intros [[-> | ->] [Hx Hy]]; [left; exists x | right; exists y];
      split; try reflexivity; apply in_seq; lia.
Qed.

Lemma in_neighbours_path : forall m x y,
  In y (neighbours (path_graph m) x) <-> (y = S x \/ x = S y) /\ x < m /\ y < m.
Proof.
  intros m x y. rewrite in_neighbours_iff, adj_path, num_vertices_path. tauto.
Qed.

(** The degree, through the explicit neighbour list. *)
Lemma degree_path : forall m x l,
  NoDup l -> (forall y, In y l <-> (y = S x \/ x = S y) /\ x < m /\ y < m) ->
  length (neighbours (path_graph m) x) = length l.
Proof.
  intros m x l Hnd Hl. apply Permutation_length, NoDup_Permutation.
  - apply neighbours_NoDup.
  - exact Hnd.
  - intros y. rewrite in_neighbours_path, Hl. reflexivity.
Qed.

Lemma degree_path_inner : forall m x, 0 < x -> S x < m ->
  length (neighbours (path_graph m) x) = 2.
Proof.
  intros m x H0 Hm. apply (degree_path m x [x - 1; S x]).
  - constructor; [simpl; lia | constructor; [simpl; tauto | constructor]].
  - intros y. simpl. lia.
Qed.

Lemma degree_path_end : forall m x, 2 <= m -> (x = 0 \/ x = m - 1) ->
  length (neighbours (path_graph m) x) = 1.
Proof.
  intros m x Hm [-> | ->].
  - apply (degree_path m 0 [1]); [repeat constructor; simpl; tauto |].
    intros y. simpl. lia.
  - apply (degree_path m (m - 1) [m - 2]); [repeat constructor; simpl; tauto |].
    intros y. simpl. lia.
Qed.

Lemma Forall2_in_r : forall (A B : Type) (R : A -> B -> Prop) a b y,
  Forall2 R a b -> In y b -> exists x, In x a /\ R x y.
Proof.
  intros A B R a b y HF. induction HF as [| x y' a b Hxy _ IH]; [contradiction |].
  intros [<- | Hy]; [now exists x; split; [left |] |].
  destruct (IH Hy) as (x' & Hx' & H). exists x'. split; [now right | exact H].
Qed.

(** Vertices at distance at least [r] from both ends agree after [r]
    rounds. *)
Lemma path_CR_inner : forall m r u v,
  r <= u -> r <= v -> r + u < m -> r + v < m -> CR (path_graph m) r u v.
Proof.
  intros m r. induction r as [| r IH]; intros u v Hu Hv Hu' Hv'; [apply CR_0 |].
  unfold CR. apply same_colour_S. split; [apply IH; lia |].
  exists (neighbours (path_graph m) v). split; [reflexivity |].
  apply Forall2_all_in.
  - rewrite !degree_path_inner by lia. reflexivity.
  - intros x y Hx Hy. apply in_neighbours_path in Hx, Hy. apply IH; lia.
Qed.

(** After [r] rounds two vertices have the same distance to the nearer
    end, capped at [r]. *)
Lemma path_CR_depth : forall m r u v, u < m -> v < m ->
  CR (path_graph m) r u v ->
  Nat.min (Nat.min u (m - 1 - u)) r = Nat.min (Nat.min v (m - 1 - v)) r.
Proof.
  intros m r. induction r as [| r IH]; intros u v Hu Hv H; [lia |].
  pose proof (IH u v Hu Hv (proj1 H)) as Hr.
  assert (Aux : forall u v, u < m -> v < m -> CR (path_graph m) (S r) u v ->
                  ~ (S r <= Nat.min u (m - 1 - u) /\ Nat.min v (m - 1 - v) = r)).
  { clear u v Hu Hv H Hr. intros u v Hu Hv H [Hau Hav].
    destruct H as [_ Hm]. destruct r as [| r].
    - apply reorder_match_length in Hm.
      rewrite degree_path_inner, degree_path_end in Hm by lia. discriminate.
    - destruct Hm as (l & Hp & HF).
      set (w := if v <=? m - 1 - v then v - 1 else S v).
      assert (Hw : In w (neighbours (path_graph m) v))
        by (apply in_neighbours_path; unfold w; destruct (Nat.leb_spec v (m - 1 - v)); lia).
      assert (Haw : Nat.min w (m - 1 - w) = r)
        by (unfold w; destruct (Nat.leb_spec v (m - 1 - v)); lia).
      apply (Permutation_in w (Permutation_sym Hp)) in Hw.
      destruct (Forall2_in_r _ _ _ _ _ w HF Hw) as (x & Hx & Hxw).
      apply in_neighbours_path in Hx.
      assert (Hw' : w < m) by (unfold w; destruct (Nat.leb_spec v (m - 1 - v)); lia).
      pose proof (IH x w ltac:(lia) Hw' Hxw). lia. }
  pose proof (Aux u v Hu Hv H).
  pose proof (Aux v u Hv Hu (same_colour_sym_all _ _ _ _ _ H)). lia.
Qed.

(** Every round of colour refinement splits some pair. *)
Theorem CR_rounds_strict : forall k, exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ CR g k i j /\ ~ CR g (S k) i j.
Proof.
  intros k. exists (path_graph (2 * k + 4)), k, (S k).
  rewrite num_vertices_path. repeat split; try lia.
  - apply path_CR_inner; lia.
  - intros H. apply path_CR_depth in H; lia.
Qed.

(* ================================================================= *)
(** ** Same neighbours: two leaves of a star

    The star with centre 0 and leaves 1, 2, 3. *)

Definition g_star : graph := {|
  dim := 0; vertex_attrs := [[]; []; []; []];
  edges := [(0, 1); (0, 2); (0, 3)]
|}.

Lemma star_same_nbrs_1_2 : same_nbrs g_star 1 2.
Proof.
  intros v Hv. cbn in Hv.
  do 4 (destruct v as [| v]; [cbn; intuition discriminate |]). lia.
Qed.

(* ================================================================= *)
(** ** Automorphisms: two adjacent vertices of a 4-cycle *)

Definition g_c4 : graph := {|
  dim := 0; vertex_attrs := [[]; []; []; []];
  edges := [(0, 1); (1, 2); (2, 3); (3, 0)]
|}.

(** The rotation by one step. *)
Definition rot4 (v : nat) : nat :=
  match v with 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => v end.

Lemma c4_rot4_automorphism : is_automorphism g_c4 rot4.
Proof.
  repeat split.
  - intros i Hi. cbn in *. do 4 (destruct i as [| i]; [cbn; lia |]). lia.
  - intros i j Hi Hj E. cbn in Hi, Hj.
    do 4 (destruct i as [| i]; [do 4 (destruct j as [| j]; [cbn in E; congruence |]); lia |]).
    lia.
  - intros j Hj. cbn in Hj. exists (match j with 0 => 3 | S j' => j' end).
    do 4 (destruct j as [| j]; [split; [cbn; lia | reflexivity] |]). lia.
  - intros i j Hi Hj. cbn in Hi, Hj.
    do 4 (destruct i as [| i]; [do 4 (destruct j as [| j]; [reflexivity |]); lia |]).
    lia.
Qed.

Lemma c4_Aut_0_1 : Aut g_c4 0 1.
Proof. exists rot4. split; [exact c4_rot4_automorphism | reflexivity]. Qed.

(** 3 is a neighbour of 0, not of 1. *)
Lemma c4_not_same_nbrs_0_1 : ~ same_nbrs g_c4 0 1.
Proof.
  intros H. assert (H3 : adj g_c4 0 3 = true /\ 3 <> 1) by (split; [reflexivity | lia]).
  apply (H 3 ltac:(cbn; lia)) in H3 as [E _]. discriminate.
Qed.

(* ================================================================= *)
(** ** The stable colouring: a triangle and a 4-cycle

    Seven vertices, all attributes [[0]]. A triangle 0-1-2 and,
    disconnected from it, a 4-cycle 3-4-5-6. Every vertex has degree
    2, so all pairs are CR-similar in every round; but no automorphism
    maps the triangle to the 4-cycle.

<<
      0         3---4
     / \        |   |
    1---2       6---5
>>
*)

Definition g_c3c4 : graph := {|
  dim   := 1;
  vertex_attrs := [[0]; [0]; [0]; [0]; [0]; [0]; [0]];
  edges := [(0, 1); (1, 2); (2, 0); (3, 4); (4, 5); (5, 6); (6, 3)]
|}.

(** [u] lies on a triangle. *)
Definition in_triangle (g : graph) (u : nat) : Prop :=
  exists a b, a < num_vertices g /\ b < num_vertices g /\
    adj g u a = true /\ adj g a b = true /\ adj g b u = true.

Definition in_triangleb (g : graph) (u : nat) : bool :=
  let vs := seq 0 (num_vertices g) in
  existsb (fun a => existsb (fun b => adj g u a && adj g a b && adj g b u) vs) vs.

Lemma in_triangleb_iff : forall g u, in_triangleb g u = true <-> in_triangle g u.
Proof.
  intros g u. unfold in_triangleb, in_triangle. rewrite existsb_exists. split.
  - intros (a & Ha & H). apply existsb_exists in H as (b & Hb & H).
    apply in_seq in Ha, Hb. rewrite !andb_true_iff in H.
    exists a, b. repeat split; try lia; tauto.
  - intros (a & b & Ha & Hb & H1 & H2 & H3). exists a.
    split; [apply in_seq; lia |]. apply existsb_exists. exists b.
    split; [apply in_seq; lia |]. now rewrite H1, H2, H3.
Qed.

Lemma aut_in_triangle : forall g phi u,
  is_automorphism g phi -> u < num_vertices g ->
  in_triangle g u -> in_triangle g (phi u).
Proof.
  intros g phi u (Hr & _ & _ & Ha) Hu (a & b & Ha' & Hb & H1 & H2 & H3).
  exists (phi a), (phi b). repeat split; auto; now rewrite Ha.
Qed.

(** Automorphic vertices are both on a triangle or both not. *)
Lemma Aut_in_triangle : forall g i j,
  i < num_vertices g -> Aut g i j -> (in_triangle g i <-> in_triangle g j).
Proof.
  intros g i j Hi H. pose proof (Aut_bounded g i j Hi H) as Hj.
  pose proof (Aut_sym g i j Hi Hj H) as H'.
  destruct H as (phi & Haut & <-).
  destruct H' as (psi & Haut' & Epsi).
  split; intros Ht.
  - now apply aut_in_triangle.
  - rewrite <- Epsi. now apply aut_in_triangle.
Qed.

Lemma c3c4_degree : forall i, i < num_vertices g_c3c4 -> degree g_c3c4 i = 2.
Proof.
  intros i Hi. cbn in Hi.
  do 7 (destruct i as [| i]; [reflexivity |]). lia.
Qed.

(** 0 (triangle) and 3 (4-cycle) are CR-similar in every round. *)
Lemma ex_c3c4_cr : forall k, CR g_c3c4 k 0 3.
Proof.
  intros k. apply CR_regular; [| cbn; lia | cbn; lia].
  intros i j Hi Hj. now rewrite (c3c4_degree i Hi), (c3c4_degree j Hj).
Qed.

Lemma ex_c3c4_CR_inf : CR_inf g_c3c4 0 3.
Proof. exists (num_vertices g_c3c4). split; [apply stable_at_n | apply ex_c3c4_cr]. Qed.

(** 0 lies on a triangle, 3 does not, so they are not automorphic. *)
Lemma ex_c3c4_not_aut : ~ Aut g_c3c4 0 3.
Proof.
  intros H. apply Aut_in_triangle in H; [| cbn; lia].
  assert (H0 : in_triangle g_c3c4 0) by (apply in_triangleb_iff; reflexivity).
  apply H, in_triangleb_iff in H0. discriminate.
Qed.


(* ================================================================= *)
(** ** Every step of the chain is strict *)

Lemma same_nbrs_strict : exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ same_nbrs g i j /\ i <> j.
Proof.
  exists g_star, 1, 2.
  refine (conj _ (conj _ (conj star_same_nbrs_1_2 _))); cbn; lia.
Qed.

Lemma Aut_strict : exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ Aut g i j /\ ~ same_nbrs g i j.
Proof.
  exists g_c4, 0, 1.
  refine (conj _ (conj _ (conj c4_Aut_0_1 c4_not_same_nbrs_0_1))); cbn; lia.
Qed.

Lemma CR_inf_strict : exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ CR_inf g i j /\ ~ Aut g i j.
Proof.
  exists g_c3c4, 0, 3.
  refine (conj _ (conj _ (conj ex_c3c4_CR_inf ex_c3c4_not_aut))); cbn; lia.
Qed.

Lemma CR_S_strict : forall k, exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ CR g (S k) i j /\ ~ CR_inf g i j.
Proof.
  intros k. destruct (CR_rounds_strict (S k)) as (g & i & j & Hi & Hj & H1 & H2).
  exists g, i, j. refine (conj Hi (conj Hj (conj H1 _))).
  intros H. apply H2. now apply (CR_inf_sub_CR g (S (S k))).
Qed.

(** Each inclusion of [structural_chain] is strict: a pair related by
    the larger relation and not by the smaller one. *)
Theorem structural_chain_strict : forall k,
  (exists g i j, i < num_vertices g /\ j < num_vertices g /\
     same_nbrs g i j /\ i <> j) /\
  (exists g i j, i < num_vertices g /\ j < num_vertices g /\
     Aut g i j /\ ~ same_nbrs g i j) /\
  (exists g i j, i < num_vertices g /\ j < num_vertices g /\
     CR_inf g i j /\ ~ Aut g i j) /\
  (exists g i j, i < num_vertices g /\ j < num_vertices g /\
     CR g (S k) i j /\ ~ CR_inf g i j) /\
  (exists g i j, i < num_vertices g /\ j < num_vertices g /\
     CR g k i j /\ ~ CR g (S k) i j).
Proof.
  intros k. exact (conj same_nbrs_strict (conj Aut_strict (conj CR_inf_strict
    (conj (CR_S_strict k) (CR_rounds_strict k))))).
Qed.
