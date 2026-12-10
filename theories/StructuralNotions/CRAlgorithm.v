(** * CRAlgorithm

    Colour refinement (1-WL), the algorithm (thesis Ch. 5). It computes
    [CRSpec.same_colour] and [CRSpec.same_colour_inf] with Alg. 1 of the
    thesis, made concrete as Grohe et al. 2021 suggest: one naive round
    at a time (Sec. 2), and in every round the multisets are sorted
    lexicographically and labelled by integers (Sec. 4). This is not
    their quasilinear algorithm, which yields only the stable colouring.

    The algorithm is built from small list functions, each with its
    own lemma:
    1. [adj_lists]: adjacency lists, once per graph.
    2. [nbr_colours]: every vertex's neighbour colours, sorted. Once
       per graph, the adjacent pairs are sorted by target; per round,
       one linear merge with the colouring ([attach]) gives
       (source, colour of target), and sorting these by (source,
       colour) and grouping by source gives the lists.
    3. [signatures]: own colour, then the sorted neighbour colours.
    4. [relabel]: sort the signatures, number the distinct ones,
       return the numbers in vertex order, with the number of classes.
    5. [cr_run]: round 0, then up to [fuel] rounds; stops as soon as a
       round adds no colour class.

    Nothing in this file is trusted. Headline theorems: the matching
    theorems [cr_run_iff] (fuel [k], [same_colour] after [k] rounds)
    and [cr_run_inf_iff] (fuel [n], the stable colouring). Colour
    refinement reaches the checker as a 0/1 distance at [eps = 0]:
    [d_cr] and [d_cr_inf], with the checks [check_cr] and
    [check_cr_inf], whose guarantees are stated over [CR] and
    [CR_inf]. *)

From Stdlib Require Import Arith Bool List Lia Permutation Sorted Mergesort Orders.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker Lists.
From IFGraphData.StructuralNotions Require Import CRSpec.

(* ================================================================= *)
(** ** Colourings *)

(** A colouring stores the colour of vertex [u] at position [u]. *)
Definition colouring := list nat.

Definition col_at (c : colouring) (u : nat) : nat := nth u c 0.

(** [c] gives two vertices equal colours iff [same_colour] after
    [r] rounds relates them. *)
Definition agrees (g : graph) (c0 : nat -> list nat) (r : nat) (c : colouring)
  : Prop :=
  forall v w, v < num_vertices g -> w < num_vertices g ->
    (col_at c v = col_at c w <-> same_colour g c0 r v w).

(** Inputs: [i]: first index; [l]: list. Each element with its index. *)
Fixpoint tag_from {A : Type} (i : nat) (l : list A) : list (A * nat) :=
  match l with
  | [] => []
  | x :: t => (x, i) :: tag_from (S i) t
  end.

Lemma in_tag_from : forall (A : Type) (l : list A) i x v d,
  In (x, v) (tag_from i l) <-> i <= v < i + length l /\ x = nth (v - i) l d.
Proof.
  intros A l. induction l as [| y t IH]; intros i x v d; simpl.
  - split; [tauto | lia].
  - rewrite IH. split.
    + intros [E | [Hv Ex]].
      * injection E as -> ->. rewrite Nat.sub_diag. split; [lia | reflexivity].
      * split; [lia |]. rewrite Ex. replace (v - i) with (S (v - S i)) by lia.
        reflexivity.
    + intros [Hv Ex]. destruct (Nat.eq_dec v i) as [-> | Hne].
      * left. rewrite Nat.sub_diag in Ex. now subst.
      * right. split; [lia |]. rewrite Ex.
        replace (v - i) with (S (v - S i)) by lia. reflexivity.
Qed.

Lemma tag_from_snd : forall (A : Type) (l : list A) i,
  map snd (tag_from i l) = seq i (length l).
Proof.
  intros A l. induction l as [| y t IH]; intros i; simpl; [reflexivity |].
  now rewrite IH.
Qed.

(* ================================================================= *)
(** ** Orders and sorting (Stdlib [Mergesort]) *)

(** Lexicographic order on lists of numbers. *)
Fixpoint lex_leb (a b : list nat) : bool :=
  match a, b with
  | [], _ => true
  | _ :: _, [] => false
  | x :: a', y :: b' => (x <? y) || ((x =? y) && lex_leb a' b')
  end.

Lemma lex_leb_cons : forall x y a b,
  lex_leb (x :: a) (y :: b) = true <-> x < y \/ (x = y /\ lex_leb a b = true).
Proof.
  intros. simpl. rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq.
  reflexivity.
Qed.

Lemma lex_leb_refl : forall a, lex_leb a a = true.
Proof.
  induction a as [| x a IH]; [reflexivity |]. apply lex_leb_cons. now right.
Qed.

Lemma lex_leb_total : forall a b, lex_leb a b = true \/ lex_leb b a = true.
Proof.
  induction a as [| x a IH]; intros [| y b]; auto.
  rewrite !lex_leb_cons. destruct (Nat.lt_trichotomy x y) as [H | [-> | H]]; auto.
  destruct (IH b); auto.
Qed.

Lemma lex_leb_trans : forall a b c,
  lex_leb a b = true -> lex_leb b c = true -> lex_leb a c = true.
Proof.
  induction a as [| x a IH]; intros [| y b] [| z c] H1 H2;
    try reflexivity; try discriminate.
  rewrite lex_leb_cons in *.
  destruct H1 as [H1 | [-> H1]], H2 as [H2 | [-> H2]];
    try (left; lia). right. split; [reflexivity | exact (IH _ _ H1 H2)].
Qed.

Lemma lex_leb_antisym : forall a b,
  lex_leb a b = true -> lex_leb b a = true -> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b] H1 H2;
    try reflexivity; try discriminate.
  rewrite lex_leb_cons in *.
  destruct H1 as [H1 | [-> H1]], H2 as [H2 | [E H2]]; try lia.
  - now rewrite (IH b H1 H2).
Qed.

Module NatLe <: TotalLeBool.
  Definition t := nat.
  Definition leb : t -> t -> bool := Nat.leb.
  Lemma leb_total : forall x y, leb x y = true \/ leb y x = true.
  Proof.
    intros x y. unfold leb. rewrite !Nat.leb_le. lia.
  Qed.
End NatLe.
Module NatSort := Sort NatLe.

(** (signature, vertex) pairs by signature. *)
Module SigLe <: TotalLeBool.
  Definition t := (list nat * nat)%type.
  Definition leb (p q : t) : bool := lex_leb (fst p) (fst q).
  Lemma leb_total : forall p q, leb p q = true \/ leb q p = true.
  Proof. intros p q. apply lex_leb_total. Qed.
End SigLe.
Module SigSort := Sort SigLe.

(** Pairs of numbers by their first component. *)
Module FstLe <: TotalLeBool.
  Definition t := (nat * nat)%type.
  Definition leb (p q : t) : bool := fst p <=? fst q.
  Lemma leb_total : forall p q, leb p q = true \/ leb q p = true.
  Proof. intros p q. unfold leb. rewrite !Nat.leb_le. lia. Qed.
End FstLe.
Module FstSort := Sort FstLe.

Lemma NatSort_sorted : forall l, Sorted le (NatSort.sort l).
Proof.
  intros l. apply (Sorted_impl _ (fun x y => is_true (NatLe.leb x y)));
    [| apply NatSort.Sorted_sort].
  intros x y H. now apply Nat.leb_le.
Qed.

Lemma SigSort_sorted : forall l,
  StronglySorted (fun p q => lex_leb (fst p) (fst q) = true) (SigSort.sort l).
Proof.
  intros l. apply SigSort.StronglySorted_sort.
  intros p q r. apply lex_leb_trans.
Qed.

Lemma FstSort_sorted : forall l,
  StronglySorted (fun p q : nat * nat => fst p <= fst q) (FstSort.sort l).
Proof.
  intros l. apply (StronglySorted_impl _ (fun p q => is_true (FstLe.leb p q))).
  - intros p q H. now apply Nat.leb_le.
  - apply FstSort.StronglySorted_sort.
    intros p q r. unfold is_true, FstLe.leb. rewrite !Nat.leb_le. lia.
Qed.

(* ================================================================= *)
(** ** Step 1: adjacency lists, once per graph *)

(** Inputs: [g]: graph. Every edge in both orientations, only
    endpoints [< num_vertices g]. *)
Definition directed_edges (g : graph) : list (nat * nat) :=
  filter (fun '(a, b) => (a <? num_vertices g) && (b <? num_vertices g))
         (flat_map (fun '(a, b) => [(a, b); (b, a)]) (edges g)).

(** Inputs: [v]: key; [l]: pairs. The second components of the
    leading pairs with first component [v], and the rest of [l]. *)
Fixpoint take_key (v : nat) (l : list (nat * nat)) : list nat * list (nat * nat) :=
  match l with
  | (a, x) :: t =>
      if a =? v then (let (xs, r) := take_key v t in (x :: xs, r)) else ([], l)
  | [] => ([], [])
  end.

(** Inputs: [v]: first key; [cnt]: number of keys; [l]: pairs sorted
    by first component. Entry [i]: second components for key [v + i]. *)
Fixpoint group_from (v cnt : nat) (l : list (nat * nat)) : list (list nat) :=
  match cnt with
  | 0 => []
  | S cnt' => let (xs, r) := take_key v l in xs :: group_from (S v) cnt' r
  end.

(** Remove repeated elements of a sorted list; [x] is the last kept one. *)
Fixpoint dedup_from (x : nat) (l : list nat) : list nat :=
  match l with
  | [] => []
  | y :: t => if x =? y then dedup_from x t else y :: dedup_from y t
  end.

Definition dedup_sorted (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: t => x :: dedup_from x t
  end.

(** Inputs: [g]: graph. Entry [v]: the neighbours of [v], sorted,
    without repetitions. *)
Definition adj_lists (g : graph) : list (list nat) :=
  map (fun ns => dedup_sorted (NatSort.sort ns))
      (group_from 0 (num_vertices g) (FstSort.sort (directed_edges g))).

Lemma in_directed_edges : forall g a b,
  In (a, b) (directed_edges g) <->
  (a < num_vertices g /\ b < num_vertices g) /\
  (In (a, b) (edges g) \/ In (b, a) (edges g)).
Proof.
  intros g a b. unfold directed_edges. rewrite filter_In, in_flat_map.
  rewrite andb_true_iff, !Nat.ltb_lt. split.
  - intros [([x y] & Hin & H) Hab]. split; [exact Hab |].
    destruct H as [E | [E | []]]; injection E as -> ->; auto.
  - intros [Hab [H | H]]; split; try exact Hab.
    + exists (a, b). split; [exact H | now left].
    + exists (b, a). split; [exact H | right; now left].
Qed.

Lemma take_key_spec : forall v l,
  StronglySorted (fun p q : nat * nat => fst p <= fst q) l ->
  (forall p, In p l -> v <= fst p) ->
  take_key v l = (map snd (filter (fun p => fst p =? v) l),
                  filter (fun p => negb (fst p =? v)) l).
Proof.
  intros v l. induction l as [| [a x] t IH]; intros Hs Hv; [reflexivity |].
  inversion Hs as [| a' t' Ht Hf]; subst. rewrite Forall_forall in Hf.
  cbn [take_key filter fst]. destruct (a =? v) eqn:E.
  - rewrite IH; [reflexivity | exact Ht |].
    intros p Hp. apply Hv. now right.
  - assert (Ha : v < a).
    { apply Nat.eqb_neq in E. specialize (Hv (a, x) (or_introl eq_refl)).
      simpl in Hv. lia. }
    cbn. rewrite filter_none, filter_all; [reflexivity | |].
    + intros p Hp. specialize (Hf p Hp). simpl in Hf.
      apply negb_true_iff, Nat.eqb_neq. lia.
    + intros p Hp. specialize (Hf p Hp). simpl in Hf. apply Nat.eqb_neq. lia.
Qed.

Lemma group_from_spec : forall cnt v l,
  StronglySorted (fun p q : nat * nat => fst p <= fst q) l ->
  (forall p, In p l -> v <= fst p) ->
  length (group_from v cnt l) = cnt /\
  forall i, i < cnt ->
    nth i (group_from v cnt l) [] = map snd (filter (fun p => fst p =? v + i) l).
Proof.
  induction cnt as [| cnt IH]; intros v l Hs Hv; [split; [reflexivity | lia] |].
  cbn [group_from]. rewrite take_key_spec by assumption.
  set (r := filter (fun p => negb (fst p =? v)) l).
  assert (Hr : StronglySorted (fun p q : nat * nat => fst p <= fst q) r)
    by now apply StronglySorted_filter.
  assert (Hrv : forall p, In p r -> S v <= fst p).
  { intros p Hp. apply filter_In in Hp as [Hp E].
    apply negb_true_iff, Nat.eqb_neq in E. specialize (Hv p Hp). lia. }
  destruct (IH (S v) r Hr Hrv) as [Hlen Hnth]. split; [simpl; congruence |].
  intros [| i] Hi; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite Hnth by lia. unfold r. rewrite filter_filter_sub.
    + f_equal. apply filter_ext. intros p. f_equal. lia.
    + intros p E. apply Nat.eqb_eq in E. apply negb_true_iff, Nat.eqb_neq. lia.
Qed.

Lemma dedup_from_spec : forall l x,
  Sorted le (x :: l) ->
  StronglySorted lt (dedup_from x l) /\
  (forall y, In y (dedup_from x l) -> x < y) /\
  (forall y, In y (dedup_from x l) \/ x = y <-> In y l \/ x = y).
Proof.
  induction l as [| y t IH]; intros x Hs.
  - split; [constructor |]. split; [intros y [] | reflexivity].
  - inversion Hs as [| x' l' Hs' Hd]; subst. inversion Hd as [| b l'' Hxy]; subst.
    cbn [dedup_from]. destruct (x =? y) eqn:E.
    + apply Nat.eqb_eq in E. subst y. destruct (IH x Hs') as (H1 & H2 & H3).
      split; [exact H1 |]. split; [exact H2 |].
      intros z. rewrite H3. simpl. tauto.
    + apply Nat.eqb_neq in E. destruct (IH y Hs') as (H1 & H2 & H3).
      split; [| split].
      * constructor; [exact H1 |]. apply Forall_forall. exact H2.
      * intros z [<- | Hz]; [lia |]. specialize (H2 z Hz). lia.
      * intros z. specialize (H3 z). simpl. tauto.
Qed.

Lemma dedup_sorted_spec : forall l,
  Sorted le l ->
  StronglySorted lt (dedup_sorted l) /\
  (forall y, In y (dedup_sorted l) <-> In y l).
Proof.
  intros [| x t] Hs; [split; [constructor | reflexivity] |].
  destruct (dedup_from_spec t x Hs) as (H1 & H2 & H3). split.
  - constructor; [exact H1 |]. apply Forall_forall. exact H2.
  - intros y. simpl. specialize (H3 y). tauto.
Qed.

Lemma length_adj_lists : forall g, length (adj_lists g) = num_vertices g.
Proof.
  intros g. unfold adj_lists. rewrite length_map.
  apply (group_from_spec _ 0); [apply FstSort_sorted | intros; lia].
Qed.

(** Step 1: entry [v] is [neighbours g v]. Holds on every graph. *)
Lemma adj_lists_nth : forall g v,
  v < num_vertices g -> nth v (adj_lists g) [] = neighbours g v.
Proof.
  intros g v Hv. unfold adj_lists.
  set (F := fun ns => dedup_sorted (NatSort.sort ns)).
  set (S := FstSort.sort (directed_edges g)).
  assert (HF : F [] = []) by reflexivity.
  rewrite <- HF at 1. rewrite map_nth.
  destruct (group_from_spec (num_vertices g) 0 S) as [_ Hnth];
    [apply FstSort_sorted | intros; lia |].
  rewrite (Hnth v Hv). unfold F. cbn [Nat.add].
  set (X := map snd (filter (fun p => fst p =? v) S)).
  destruct (dedup_sorted_spec (NatSort.sort X) (NatSort_sorted X)) as [H1 H2].
  apply StronglySorted_lt_eq; [exact H1 | |].
  - apply StronglySorted_filter, StronglySorted_lt_seq.
  - intros u. rewrite H2. split.
    + intros Hu. apply (Permutation_in _ (Permutation_sym (NatSort.Permuted_sort X))) in Hu.
      unfold X in Hu. apply in_map_iff in Hu as ([a b] & <- & Hab).
      apply filter_In in Hab as [Hab E]. apply Nat.eqb_eq in E. simpl in E. subst a.
      apply (Permutation_in _ (Permutation_sym (FstSort.Permuted_sort _))) in Hab.
      apply in_directed_edges in Hab as [[_ Hb] Hab].
      apply in_neighbours_iff. split; [exact Hb |]. now apply adj_iff.
    + intros Hu. apply in_neighbours_iff in Hu as [Hu Ha]. apply adj_iff in Ha.
      apply (Permutation_in _ (NatSort.Permuted_sort X)).
      unfold X. apply in_map_iff. exists (v, u). split; [reflexivity |].
      apply filter_In. split; [| apply Nat.eqb_refl].
      apply (Permutation_in _ (FstSort.Permuted_sort _)).
      apply in_directed_edges. auto.
Qed.

(* ================================================================= *)
(** ** Step 2: neighbour colours, by merging *)

(** (source, target) pairs by target. *)
Module SndLe <: TotalLeBool.
  Definition t := (nat * nat)%type.
  Definition leb (p q : t) : bool := snd p <=? snd q.
  Lemma leb_total : forall p q, leb p q = true \/ leb q p = true.
  Proof. intros p q. unfold leb. rewrite !Nat.leb_le. lia. Qed.
End SndLe.
Module SndSort := Sort SndLe.

(** (source, colour) pairs lexicographically. *)
Definition pair_leb (p q : nat * nat) : bool :=
  (fst p <? fst q) || ((fst p =? fst q) && (snd p <=? snd q)).

Lemma pair_leb_iff : forall p q,
  pair_leb p q = true <-> fst p < fst q \/ (fst p = fst q /\ snd p <= snd q).
Proof.
  intros p q. unfold pair_leb.
  rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq, Nat.leb_le.
  reflexivity.
Qed.

Module PairLe <: TotalLeBool.
  Definition t := (nat * nat)%type.
  Definition leb : t -> t -> bool := pair_leb.
  Lemma leb_total : forall p q, leb p q = true \/ leb q p = true.
  Proof. intros p q. unfold leb. rewrite !pair_leb_iff. lia. Qed.
End PairLe.
Module PairSort := Sort PairLe.

Lemma SndSort_sorted : forall l,
  StronglySorted (fun p q : nat * nat => snd p <= snd q) (SndSort.sort l).
Proof.
  intros l. apply (StronglySorted_impl _ (fun p q => is_true (SndLe.leb p q))).
  - intros p q H. now apply Nat.leb_le.
  - apply SndSort.StronglySorted_sort.
    intros p q r. unfold is_true, SndLe.leb. rewrite !Nat.leb_le. lia.
Qed.

Lemma PairSort_sorted : forall l,
  StronglySorted (fun p q => pair_leb p q = true) (PairSort.sort l).
Proof.
  intros l. apply PairSort.StronglySorted_sort.
  intros p q r. unfold is_true, PairLe.leb. rewrite !pair_leb_iff. lia.
Qed.

(** Inputs: [g]: graph. Every pair (source, target) of adjacent
    vertices, from the adjacency lists (both orientations, endpoints
    [< num_vertices g], no repetitions). *)
Definition adj_pairs (g : graph) : list (nat * nat) :=
  flat_map (fun '(ns, v) => map (pair v) ns) (tag_from 0 (adj_lists g)).

(** Inputs: [es]: (source, target) pairs sorted by target; [i]:
    current position; [c]: the colouring from position [i] on. One
    linear merge: every pair becomes (source, colour of target). *)
Fixpoint attach (es : list (nat * nat)) (i : nat) (c : colouring)
  : list (nat * nat) :=
  match es with
  | [] => []
  | (s, u) :: es' =>
      let c' := skipn (u - i) c in
      (s, nth 0 c' 0) :: attach es' u c'
  end.

(** Inputs: [n]: number of vertices; [es]: [adj_pairs] sorted by
    target; [c]: colouring. Entry [v]: the colours of the neighbours
    of [v], sorted. *)
Definition nbr_colours (n : nat) (es : list (nat * nat)) (c : colouring)
  : list (list nat) :=
  group_from 0 n (PairSort.sort (attach es 0 c)).

Lemma filter_fst_pairs : forall (ns : list nat) w v,
  filter (fun p => fst p =? v) (map (pair w) ns) = if w =? v then map (pair w) ns else [].
Proof.
  intros ns w v. induction ns as [| a ns IH]; simpl.
  - now destruct (w =? v).
  - rewrite IH. now destruct (w =? v).
Qed.

Lemma filter_fst_blocks_out : forall (L : list (list nat)) i v,
  v < i ->
  filter (fun p => fst p =? v) (flat_map (fun '(ns, w) => map (pair w) ns) (tag_from i L))
  = [].
Proof.
  induction L as [| ns L IH]; intros i v Hv; [reflexivity |].
  cbn [tag_from flat_map]. rewrite filter_app, filter_fst_pairs, IH by lia.
  replace (i =? v) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.

Lemma filter_fst_blocks : forall (L : list (list nat)) i v,
  i <= v < i + length L ->
  filter (fun p => fst p =? v) (flat_map (fun '(ns, w) => map (pair w) ns) (tag_from i L))
  = map (pair v) (nth (v - i) L []).
Proof.
  induction L as [| ns L IH]; intros i v Hv; [simpl in Hv; lia |].
  cbn [tag_from flat_map]. rewrite filter_app, filter_fst_pairs.
  destruct (Nat.eq_dec v i) as [-> | Hne].
  - rewrite Nat.eqb_refl, filter_fst_blocks_out by lia.
    rewrite app_nil_r, Nat.sub_diag. reflexivity.
  - replace (i =? v) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite IH by (simpl in Hv; lia).
    replace (v - i) with (S (v - S i)) by lia. reflexivity.
Qed.

Lemma filter_fst_map : forall (h : nat * nat -> nat * nat) v l,
  (forall p, fst (h p) = fst p) ->
  filter (fun p => fst p =? v) (map h l) = map h (filter (fun p => fst p =? v) l).
Proof.
  intros h v l H. induction l as [| p l IH]; simpl; [reflexivity |].
  rewrite H. destruct (fst p =? v); simpl; now rewrite IH.
Qed.

Lemma filter_fst_adj_pairs : forall g v,
  v < num_vertices g ->
  filter (fun p => fst p =? v) (adj_pairs g) = map (pair v) (neighbours g v).
Proof.
  intros g v Hv. unfold adj_pairs.
  rewrite filter_fst_blocks by (rewrite length_adj_lists; lia).
  now rewrite Nat.sub_0_r, adj_lists_nth.
Qed.

Lemma attach_spec : forall es i c,
  StronglySorted (fun p q : nat * nat => snd p <= snd q) es ->
  (forall p, In p es -> i <= snd p) ->
  attach es i (skipn i c) = map (fun p => (fst p, col_at c (snd p))) es.
Proof.
  induction es as [| [s u] es IH]; intros i c Hs Hi; [reflexivity |].
  inversion Hs as [| a t Ht Hf]; subst. rewrite Forall_forall in Hf.
  assert (Hu : i <= u) by exact (Hi (s, u) (or_introl eq_refl)).
  cbn [attach map fst snd]. rewrite skipn_skipn.
  replace (u - i + i) with u by lia. f_equal.
  - unfold col_at. now rewrite nth_skipn, Nat.add_0_r.
  - apply IH; [exact Ht |]. intros p Hp. exact (Hf p Hp).
Qed.

Lemma Permutation_filter_ : forall (A : Type) (f : A -> bool) l l',
  Permutation l l' -> Permutation (filter f l) (filter f l').
Proof.
  intros A f l l' H. induction H; simpl.
  - constructor.
  - destruct (f x); [now constructor | exact IHPermutation].
  - destruct (f x), (f y); try constructor; reflexivity.
  - now apply (Permutation_trans IHPermutation1).
Qed.

Lemma nbr_colours_spec : forall g c,
  length (nbr_colours (num_vertices g) (SndSort.sort (adj_pairs g)) c)
    = num_vertices g /\
  forall v, v < num_vertices g ->
    let S := nth v (nbr_colours (num_vertices g) (SndSort.sort (adj_pairs g)) c) [] in
    Sorted le S /\ Permutation S (map (col_at c) (neighbours g v)).
Proof.
  intros g c. unfold nbr_colours.
  set (es := SndSort.sort (adj_pairs g)).
  assert (Ha : attach es 0 c = map (fun p => (fst p, col_at c (snd p))) es).
  { rewrite <- (skipn_0 c) at 1. apply attach_spec; [apply SndSort_sorted | intros; lia]. }
  set (P := PairSort.sort (attach es 0 c)).
  assert (HP : StronglySorted (fun p q : nat * nat => fst p <= fst q) P).
  { apply (StronglySorted_impl _ (fun p q => pair_leb p q = true));
      [| apply PairSort_sorted].
    intros p q H. apply pair_leb_iff in H. lia. }
  destruct (group_from_spec (num_vertices g) 0 P HP ltac:(intros; lia)) as [Hlen Hnth].
  split; [exact Hlen |]. intros v Hv. cbv zeta. rewrite (Hnth v Hv). cbn [Nat.add].
  split.
  - apply StronglySorted_Sorted, StronglySorted_map.
    apply (StronglySorted_impl_in _ (fun p q => pair_leb p q = true)).
    + intros p q Hp Hq H. apply filter_In in Hp as [_ Ep], Hq as [_ Eq].
      apply Nat.eqb_eq in Ep, Eq. apply pair_leb_iff in H. lia.
    + apply StronglySorted_filter, PairSort_sorted.
  - apply (Permutation_trans (l' := map snd (filter (fun p => fst p =? v) (attach es 0 c)))).
    + apply Permutation_map, Permutation_filter_, Permutation_sym, PairSort.Permuted_sort.
    + rewrite Ha, filter_fst_map by reflexivity. rewrite map_map. cbn [snd].
      apply (Permutation_trans (l' := map (fun p => col_at c (snd p))
                                       (filter (fun p => fst p =? v) (adj_pairs g)))).
      * apply Permutation_map, Permutation_filter_, Permutation_sym, SndSort.Permuted_sort.
      * rewrite filter_fst_adj_pairs by exact Hv. rewrite map_map. reflexivity.
Qed.

(* ================================================================= *)
(** ** Step 3: signatures *)

(** Inputs: [c]: colouring; [nc]: sorted neighbour colours. Entry
    [v]: the colour of [v], then its neighbours' colours. The
    neighbour colours come sorted from step 2. *)
Definition sig_of (p : nat * list nat) : list nat := fst p :: snd p.

Definition signatures (c : colouring) (nc : list (list nat)) : list (list nat) :=
  map sig_of (combine c nc).

(** Inputs: [g]: graph. What one round needs, computed once per
    graph: the number of vertices and [adj_pairs] sorted by target. *)
Definition prepare (g : graph) : nat * list (nat * nat) :=
  (num_vertices g, SndSort.sort (adj_pairs g)).

(** Inputs: [p]: [prepare g]; [c]: colouring. The signatures of one
    round. *)
Definition round_sigs (p : nat * list (nat * nat)) (c : colouring)
  : list (list nat) :=
  signatures c (nbr_colours (fst p) (snd p) c).

(** What the later steps use: the signature of [v] is its colour
    followed by a sorted reordering of its neighbours' colours. *)
Lemma round_sigs_spec : forall g c,
  length c = num_vertices g ->
  length (round_sigs (prepare g) c) = num_vertices g /\
  forall v, v < num_vertices g ->
    exists S, nth v (round_sigs (prepare g) c) [] = col_at c v :: S /\
              Sorted le S /\ Permutation S (map (col_at c) (neighbours g v)).
Proof.
  intros g c Hc. unfold round_sigs, signatures, prepare. cbn [fst snd].
  destruct (nbr_colours_spec g c) as [Hlen Hnth].
  set (nc := nbr_colours (num_vertices g) (SndSort.sort (adj_pairs g)) c) in *.
  assert (Hl : length c = length nc) by congruence.
  split.
  - rewrite length_map, length_combine. lia.
  - intros v Hv. exists (nth v nc []).
    split; [| exact (Hnth v Hv)].
    rewrite (nth_indep _ [] (sig_of (0, [])))
      by (rewrite length_map, length_combine; lia).
    rewrite map_nth, combine_nth by exact Hl. reflexivity.
Qed.

(* ================================================================= *)
(** ** Step 4: relabelling *)

(** Inputs: [prev]: previous signature; [k]: its number; [l]:
    (signature, vertex) pairs, sorted by signature. Numbers the
    entries: the same number as the previous entry for an equal
    signature, the next number otherwise. Also returns the last
    number. *)
Fixpoint number (prev : list nat) (k : nat) (l : list (list nat * nat))
  : list ((list nat * nat) * nat) * nat :=
  match l with
  | [] => ([], k)
  | (s, v) :: t =>
      let k' := if list_eq_dec Nat.eq_dec s prev then k else S k in
      let (out, kf) := number s k' t in
      (((s, v), k') :: out, kf)
  end.

(** (vertex, number) of a numbered entry. *)
Definition strip (e : (list nat * nat) * nat) : nat * nat := (snd (fst e), snd e).

(** Inputs: [sigs]: entry [v] is the signature of vertex [v].
    Returns the colouring (entry [v]: the number of the signature of
    [v]) and the number of colour classes. *)
Definition relabel (sigs : list (list nat)) : colouring * nat :=
  match SigSort.sort (tag_from 0 sigs) with
  | [] => ([], 0)
  | (s, v) :: rest =>
      let (out, kf) := number s 0 ((s, v) :: rest) in
      (map snd (FstSort.sort (map strip out)), S kf)
  end.

Lemma number_spec : forall l prev k,
  StronglySorted (fun p q => lex_leb (fst p) (fst q) = true) l ->
  (forall p, In p l -> lex_leb prev (fst p) = true) ->
  let (out, kf) := number prev k l in
  map fst out = l /\
  (forall p x p' x', In (p, x) out -> In (p', x') out ->
     (x = x' <-> fst p = fst p')) /\
  (forall p x, In (p, x) out -> k <= x <= kf /\ (x = k <-> fst p = prev)) /\
  k <= kf /\
  (forall x, k < x <= kf -> exists p, In (p, x) out).
Proof.
  induction l as [| [s v] t IH]; intros prev k Hs Hp.
  - simpl. repeat split; intros; try contradiction; lia.
  - inversion Hs as [| a t' Ht Hf]; subst. rewrite Forall_forall in Hf.
    simpl in Hf.
    assert (Hps : lex_leb prev s = true) by exact (Hp (s, v) (or_introl eq_refl)).
    cbn [number].
    set (k' := if list_eq_dec Nat.eq_dec s prev then k else S k).
    assert (Hk1 : k <= k' <= S k)
      by (unfold k'; destruct (list_eq_dec Nat.eq_dec s prev); lia).
    assert (Hk2 : k' = k <-> s = prev)
      by (unfold k'; destruct (list_eq_dec Nat.eq_dec s prev); split; congruence || lia).
    clearbody k'.
    specialize (IH s k' Ht Hf).
    destruct (number s k' t) as [out kf].
    destruct IH as (H1 & H2 & H3 & H4 & H5).
    assert (Hin : forall p x, In (p, x) out -> In p t).
    { intros p x Hpx. rewrite <- H1. apply in_map_iff. now exists (p, x). }
    split; [| split; [| split; [| split]]].
    + simpl. now rewrite H1.
    + intros p x p' x' Hpx Hpx'.
      destruct Hpx as [E | E], Hpx' as [E' | E'].
      * injection E as <- <-. injection E' as <- <-. tauto.
      * injection E as <- <-. destruct (H3 p' x' E') as [_ H]. simpl.
        split; intros Hq; symmetry; apply H; symmetry; exact Hq.
      * injection E' as <- <-. exact (proj2 (H3 p x E)).
      * exact (H2 p x p' x' E E').
    + intros p x [E | E].
      * injection E as <- <-. simpl. split; [lia | exact Hk2].
      * destruct (H3 p x E) as [Hx Hxs]. split; [lia |]. split.
        -- intros ->. assert (k' = k) as Ek by lia.
           apply Hk2 in Ek. rewrite <- Ek. apply Hxs. lia.
        -- intros Hfp. pose proof (Hf p (Hin p x E)) as Hsp.
           rewrite Hfp in Hsp. pose proof (lex_leb_antisym _ _ Hps Hsp) as Eps.
           subst s. assert (k' = k) as Ek by now apply Hk2.
           rewrite <- Ek. apply Hxs. exact Hfp.
    + lia.
    + intros x Hx. destruct (Nat.eq_dec x k') as [-> | Hne].
      * exists (s, v). now left.
      * destruct (H5 x ltac:(lia)) as (p & Hp'). exists p. now right.
Qed.

(** Step 4: two vertices get equal numbers iff their signatures are
    equal; the numbers are [0 .. K-1], all used, with [K] the number
    of classes (the last number + 1). *)
Lemma relabel_spec : forall sigs c K,
  relabel sigs = (c, K) ->
  length c = length sigs /\
  (forall v w, v < length sigs -> w < length sigs ->
     (col_at c v = col_at c w <-> nth v sigs [] = nth w sigs [])) /\
  (forall v, v < length sigs -> col_at c v < K) /\
  (forall x, x < K -> exists v, v < length sigs /\ col_at c v = x).
Proof.
  intros sigs c K E. set (n := length sigs).
  set (T := tag_from 0 sigs).
  assert (HT : forall s v, In (s, v) T <-> v < n /\ s = nth v sigs []).
  { intros s v. unfold T. rewrite (in_tag_from _ _ _ _ _ []).
    rewrite Nat.sub_0_r. fold n. split; intros [H1 H2]; split; auto; lia. }
  assert (HTs : map snd T = seq 0 n) by apply tag_from_snd.
  pose proof (SigSort.Permuted_sort T) as HpT.
  pose proof (SigSort_sorted T) as HsT.
  unfold relabel in E. fold T in E.
  destruct (SigSort.sort T) as [| [s0 v0] rest] eqn:EL.
  - injection E as <- <-.
    assert (Hn : n = 0).
    { apply Permutation_sym, Permutation_nil in HpT. rewrite HpT in HTs.
      rewrite <- (length_seq n 0), <- HTs. reflexivity. }
    rewrite Hn. repeat split; intros; lia.
  - set (L := (s0, v0) :: rest) in *.
    assert (HL0 : forall p, In p L -> lex_leb s0 (fst p) = true).
    { intros p [<- | Hp]; [apply lex_leb_refl |].
      inversion HsT as [| a t Ht Hf]; subst. rewrite Forall_forall in Hf.
      exact (Hf p Hp). }
    pose proof (number_spec L s0 0 HsT HL0) as HN.
    destruct (number s0 0 L) as [out kf] eqn:EN.
    destruct HN as (N1 & N2 & N3 & N4 & N5).
    injection E as <- <-.
    set (B := FstSort.sort (map strip out)).
    pose proof (FstSort.Permuted_sort (map strip out)) as HpB. fold B in HpB.
    assert (HB : map fst B = seq 0 n).
    { apply sorted_perm_eq.
      - apply StronglySorted_Sorted. apply StronglySorted_map, FstSort_sorted.
      - apply StronglySorted_lt_le, StronglySorted_lt_seq.
      - rewrite <- HTs. apply (Permutation_trans (Permutation_map fst (Permutation_sym HpB))).
        rewrite map_map. replace (map (fun x => fst (strip x)) out) with (map snd (map fst out))
          by (rewrite map_map; reflexivity).
        rewrite N1. apply Permutation_map. now apply Permutation_sym. }
    assert (HlenB : length B = n)
      by (rewrite <- (length_map fst), HB; apply length_seq).
    assert (Hentry : forall s v x, In ((s, v), x) out -> v < n /\ s = nth v sigs []).
    { intros s v x Hin. apply HT.
      apply (Permutation_in _ (Permutation_sym HpT)). fold L. rewrite <- N1.
      apply in_map_iff. now exists ((s, v), x). }
    assert (Hcol : forall s v x, In ((s, v), x) out -> col_at (map snd B) v = x).
    { intros s v x Hin. destruct (Hentry s v x Hin) as [Hv Hs].
      set (q := nth v B (0, 0)).
      assert (Hq : In q B) by (apply nth_In; lia).
      assert (Hfq : fst q = v).
      { unfold q. rewrite <- (map_nth fst B (0, 0) v). simpl fst.
        rewrite HB. now apply seq_nth. }
      apply (Permutation_in _ (Permutation_sym HpB)) in Hq.
      apply in_map_iff in Hq as ([[s' v'] x'] & Eq & Hin').
      unfold strip in Eq. simpl in Eq.
      assert (v' = v) as -> by (rewrite <- Hfq, <- Eq; reflexivity).
      unfold col_at. rewrite (nth_indep _ 0 (snd (0, 0))) by (rewrite length_map; lia).
      rewrite map_nth. fold q. rewrite <- Eq. simpl.
      destruct (Hentry s' v x' Hin') as [_ Hs'].
      symmetry. apply (N2 _ _ _ _ Hin Hin'). simpl. congruence. }
    assert (Hex : forall v, v < n -> exists s x, In ((s, v), x) out).
    { intros v Hv. assert (Hin : In (nth v sigs [], v) L).
      { apply (Permutation_in _ HpT). fold L. now apply HT. }
      rewrite <- N1 in Hin. apply in_map_iff in Hin as ([p x] & Ep & Hin).
      simpl in Ep. subst p. now exists (nth v sigs []), x. }
    split; [| split; [| split]].
    + rewrite length_map. exact HlenB.
    + intros v w Hv Hw.
      destruct (Hex v Hv) as (sv & xv & Hiv). destruct (Hex w Hw) as (sw & xw & Hiw).
      rewrite (Hcol _ _ _ Hiv), (Hcol _ _ _ Hiw).
      destruct (Hentry _ _ _ Hiv) as [_ <-]. destruct (Hentry _ _ _ Hiw) as [_ <-].
      exact (N2 _ _ _ _ Hiv Hiw).
    + intros v Hv. destruct (Hex v Hv) as (sv & xv & Hiv).
      rewrite (Hcol _ _ _ Hiv). specialize (N3 _ _ Hiv). lia.
    + intros x Hx. destruct (Nat.eq_dec x 0) as [-> | Hne].
      * assert (Hin : In (s0, v0) (map fst out)) by (rewrite N1; now left).
        apply in_map_iff in Hin as ([p x0] & Ep & Hin). simpl in Ep. subst p.
        exists v0. split; [exact (proj1 (Hentry _ _ _ Hin)) |].
        rewrite (Hcol _ _ _ Hin). apply (N3 _ _ Hin). reflexivity.
      * destruct (N5 x ltac:(lia)) as ([s v] & Hin).
        exists v. split; [exact (proj1 (Hentry _ _ _ Hin)) |].
        exact (Hcol _ _ _ Hin).
Qed.

(** Relabelling signatures that are equal exactly for [same_colour]
    after [r] rounds gives a colouring that agrees with it, and the
    number of colour classes. *)
Lemma relabel_agrees : forall g c0 r sigs c K,
  relabel sigs = (c, K) -> length sigs = num_vertices g ->
  (forall v w, v < num_vertices g -> w < num_vertices g ->
     (nth v sigs [] = nth w sigs [] <-> same_colour g c0 r v w)) ->
  agrees g c0 r c /\ length c = num_vertices g /\ K = num_classes g c0 r.
Proof.
  intros g c0 r sigs c K E Hlen Hsig.
  destruct (relabel_spec sigs c K E) as (H1 & H2 & H3 & H4).
  rewrite Hlen in H1, H2, H3, H4.
  assert (Hag : agrees g c0 r c).
  { intros v w Hv Hw. rewrite H2 by assumption. now apply Hsig. }
  split; [exact Hag |]. split; [exact H1 |].
  unfold num_classes.
  rewrite <- (firsts_values_length (num_vertices g) (col_at c) K H3 H4).
  f_equal. apply firsts_ext. intros i j Hi Hj.
  apply eq_true_iff_eq. rewrite Nat.eqb_eq, same_colour_eqb_iff.
  now apply Hag.
Qed.

(** One round: equal signatures iff [same_colour] one round later. *)
Lemma round_sigs_eq : forall g c0 r c v w,
  length c = num_vertices g -> agrees g c0 r c ->
  v < num_vertices g -> w < num_vertices g ->
  (nth v (round_sigs (prepare g) c) [] = nth w (round_sigs (prepare g) c) []
   <-> same_colour g c0 (S r) v w).
Proof.
  intros g c0 r c v w Hc Hag Hv Hw.
  destruct (round_sigs_spec g c Hc) as [_ Hs].
  destruct (Hs v Hv) as (Sv & -> & Hsv & Hpv).
  destruct (Hs w Hw) as (Sw & -> & Hsw & Hpw).
  rewrite same_colour_S.
  assert (Hnb : forall x y, In x (neighbours g v) -> In y (neighbours g w) ->
            (col_at c x = col_at c y <-> same_colour g c0 r x y)).
  { intros x y Hx Hy. apply Hag; eapply neighbours_lt; eassumption. }
  split.
  - intros E. injection E as E1 E2. split; [now apply Hag |].
    apply (reorder_impl_in _ _ (fun x y => col_at c x = col_at c y)).
    + intros x y Hx Hy. now apply Hnb.
    + apply Permutation_map_reorder.
      apply (Permutation_trans (Permutation_sym Hpv)). rewrite E2. exact Hpw.
  - intros [H1 H2]. f_equal; [now apply Hag |].
    apply sorted_perm_eq; [exact Hsv | exact Hsw |].
    apply (Permutation_trans Hpv). apply (Permutation_trans (l' := map (col_at c) (neighbours g w)));
      [| now apply Permutation_sym].
    apply Permutation_map_reorder.
    apply (reorder_impl_in _ _ (same_colour g c0 r)); [| exact H2].
    intros x y Hx Hy. now apply Hnb.
Qed.

(* ================================================================= *)
(** ** Step 5: rounds with early stop *)

(** Inputs: [p]: [prepare g]; [c]: colouring; [K]: its number of
    classes; [fuel]: rounds left. Stops as soon as a round adds no
    colour class. *)
Fixpoint refine (p : nat * list (nat * nat)) (c : colouring) (K : nat) (fuel : nat)
  : colouring :=
  match fuel with
  | 0 => c
  | S f =>
      let (c', K') := relabel (round_sigs p c) in
      if K' <=? K then c else refine p c' K' f
  end.

(** Inputs: [g]: graph; [c0]: initial colouring; [fuel]: number of
    rounds. Round 0 relabels [c0], then up to [fuel] rounds. *)
Definition cr_run (g : graph) (c0 : nat -> list nat) (fuel : nat) : colouring :=
  let (c, K) := relabel (map c0 (seq 0 (num_vertices g))) in
  refine (prepare g) c K fuel.

Lemma refine_agrees : forall g c0 f r c K,
  agrees g c0 r c -> length c = num_vertices g -> K = num_classes g c0 r ->
  agrees g c0 (r + f) (refine (prepare g) c K f).
Proof.
  intros g c0 f. induction f as [| f IH]; intros r c K Hag Hc HK.
  - simpl. now rewrite Nat.add_0_r.
  - cbn [refine].
    destruct (relabel (round_sigs (prepare g) c)) as [c' K'] eqn:E.
    destruct (relabel_agrees g c0 (S r) _ c' K' E
                (proj1 (round_sigs_spec g c Hc))
                (fun v w Hv Hw => round_sigs_eq g c0 r c v w Hc Hag Hv Hw))
      as (Hag' & Hc' & HK').
    destruct (K' <=? K) eqn:Hle.
    + apply Nat.leb_le in Hle. subst K K'.
      pose proof (stable_at_classes g c0 r Hle) as Hst.
      intros v w Hv Hw. rewrite (Hag v w Hv Hw).
      apply (stable_at_le g c0 r); [exact Hst | lia | exact Hv | exact Hw].
    + replace (r + S f) with (S r + f) by lia. now apply IH.
Qed.

(* ================================================================= *)
(** ** Matching theorems *)

(** The algorithm computes [same_colour] after [k] rounds. *)
Theorem cr_run_iff : forall g c0 k i j,
  i < num_vertices g -> j < num_vertices g ->
  (col_at (cr_run g c0 k) i = col_at (cr_run g c0 k) j <-> same_colour g c0 k i j).
Proof.
  intros g c0 k i j Hi Hj. unfold cr_run.
  destruct (relabel (map c0 (seq 0 (num_vertices g)))) as [c K] eqn:E.
  destruct (relabel_agrees g c0 0 _ c K E) as (Hag & Hc & HK).
  - now rewrite length_map, length_seq.
  - intros v w Hv Hw. rewrite !nth_map_seq by assumption. reflexivity.
  - exact (refine_agrees g c0 k 0 c K Hag Hc HK i j Hi Hj).
Qed.

(** With fuel [n], the algorithm computes the stable colouring. *)
Theorem cr_run_inf_iff : forall g c0 i j,
  i < num_vertices g -> j < num_vertices g ->
  (col_at (cr_run g c0 (num_vertices g)) i = col_at (cr_run g c0 (num_vertices g)) j
   <-> same_colour_inf g c0 i j).
Proof.
  intros g c0 i j Hi Hj. rewrite cr_run_iff by assumption.
  symmetry. now apply same_colour_inf_iff_n.
Qed.

(* ================================================================= *)
(** ** Colour refinement as a distance, and the checks *)

(** Inputs: [g]: graph; [k]: number of rounds.
    0 if the colours after [k] rounds agree, else 1. The colouring is
    computed once per graph, outside the per-pair function. *)
Definition d_cr (g : graph) (k : nat) : dist :=
  let c := cr_run g (fun _ => []) k in
  fun i j => if col_at c i =? col_at c j then 0 else 1.

(** Inputs: [g]: graph. 0 if the stable colours agree, else 1. *)
Definition d_cr_inf (g : graph) : dist :=
  let c := cr_run g (fun _ => []) (num_vertices g) in
  fun i j => if col_at c i =? col_at c j then 0 else 1.

Lemma within_01 : forall (b : bool), (if b then 0 else 1) <= 0 <-> b = true.
Proof. intros [|]; split; intros; try reflexivity; try discriminate; lia. Qed.

(** The matching theorem: the distance at threshold 0 is the
    relation [CR] on the vertices. *)
Theorem d_cr_iff_CR : forall g k i j,
  i < num_vertices g -> j < num_vertices g ->
  (within (d_cr g k) 0 i j <-> CR g k i j).
Proof.
  intros g k i j Hi Hj. unfold within, d_cr, CR.
  rewrite within_01, Nat.eqb_eq. now apply cr_run_iff.
Qed.

Theorem d_cr_inf_iff_CR_inf : forall g i j,
  i < num_vertices g -> j < num_vertices g ->
  (within (d_cr_inf g) 0 i j <-> CR_inf g i j).
Proof.
  intros g i j Hi Hj. unfold within, d_cr_inf, CR_inf.
  rewrite within_01, Nat.eqb_eq. now apply cr_run_inf_iff.
Qed.

(** Inputs: [D]: dataset; [k]: number of rounds. *)
Definition check_cr (D : dataset) (k : nat) : verdict :=
  check_dist D (d_cr (ds_graph D) k) 0.

(** Inputs: [D]: dataset. The stable colouring, fuel [n]. *)
Definition check_cr_inf (D : dataset) : verdict :=
  check_dist D (d_cr_inf (ds_graph D)) 0.

(** A relation that equals [within d 0] on the vertices carries the
    checker's guarantees. *)
Section Transfer.
  Variable D : dataset.
  Variable d : dist.
  Variable R : rel.
  Hypothesis HdR : forall i j, i < num_vertices (ds_graph D) ->
    j < num_vertices (ds_graph D) -> (within d 0 i j <-> R i j).

  Lemma transfer_correct :
    match check_dist D d 0 with
    | Fair       => wf_dataset D /\ fair_ds D R
    | Unfair i j => wf_dataset D /\ violation_ds D R i j
    | IllFormed  => ~ wf_dataset D
    end.
  Proof.
    pose proof (check_dist_correct D d 0) as H.
    assert (H1 : sub_on (num_vertices (ds_graph D)) (within d 0) R)
      by (intros i j Hi Hj; now apply HdR).
    assert (H2 : sub_on (num_vertices (ds_graph D)) R (within d 0))
      by (intros i j Hi Hj; now apply HdR).
    destruct (check_dist D d 0).
    - exact H.
    - destruct H as [Hwf Hv]. split; [exact Hwf |].
      exact (violation_sub_on _ _ _ _ _ _ H1 Hv).
    - destruct H as [Hwf Hf]. split; [exact Hwf |].
      exact (fair_antitone _ _ _ _ H2 Hf).
  Qed.

  Lemma transfer_complete :
    wf_dataset D -> fair_ds D R -> check_dist D d 0 = Fair.
  Proof.
    intros Hwf Hfair. apply (check_dist_complete _ _ _ Hwf).
    apply (fair_antitone _ _ _ _ (fun i j Hi Hj => proj1 (HdR i j Hi Hj)) Hfair).
  Qed.
End Transfer.

(** One guarantee per verdict, stated over [CR]. *)
Theorem check_cr_correct : forall D k,
  match check_cr D k with
  | Fair       => wf_dataset D /\ fair_ds D (CR (ds_graph D) k)
  | Unfair i j => wf_dataset D /\
                  violation_ds D (CR (ds_graph D) k) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D k. apply transfer_correct. intros i j. apply d_cr_iff_CR.
Qed.

(** Completeness on well-formed input, stated over [CR]. *)
Theorem check_cr_complete : forall D k,
  wf_dataset D -> fair_ds D (CR (ds_graph D) k) ->
  check_cr D k = Fair.
Proof.
  intros D k. apply transfer_complete. intros i j. apply d_cr_iff_CR.
Qed.

(** One guarantee per verdict, stated over [CR_inf]. *)
Theorem check_cr_inf_correct : forall D,
  match check_cr_inf D with
  | Fair       => wf_dataset D /\ fair_ds D (CR_inf (ds_graph D))
  | Unfair i j => wf_dataset D /\
                  violation_ds D (CR_inf (ds_graph D)) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D. apply transfer_correct. intros i j. apply d_cr_inf_iff_CR_inf.
Qed.

(** Completeness on well-formed input, stated over [CR_inf]. *)
Theorem check_cr_inf_complete : forall D,
  wf_dataset D -> fair_ds D (CR_inf (ds_graph D)) ->
  check_cr_inf D = Fair.
Proof.
  intros D. apply transfer_complete. intros i j. apply d_cr_inf_iff_CR_inf.
Qed.
