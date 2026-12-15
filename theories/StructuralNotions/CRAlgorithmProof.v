(** * CRAlgorithmProof

    Colour refinement: the proofs about the algorithm of
    [CRAlgorithm] (thesis Ch. 5). Nothing here is trusted or runs.
    Each step of [CRAlgorithm] has one lemma that the rounds use (named
    in that step's header); the matching theorems [cr_run_iff] (fuel
    [k], [same_colour] after [k] rounds) and [cr_run_inf_iff] (fuel
    [n], the stable colouring) follow, then the distances and the
    checks, whose guarantees are stated over [CR] and [CR_inf]; before
    the checks, [CR] and [CR_inf] are shown not to change when the
    attributes are dropped. *)

From Stdlib Require Import Arith Bool List Lia Permutation Sorted Mergesort Orders.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker CheckerProof.
From IFGraphData.StructuralNotions Require Import Structural CRLists CRSpec CRAlgorithm.

(* ================================================================= *)
(** ** A colouring that represents a round *)

(** What every step lemma is about. *)

(** [c] gives two vertices equal colours iff [same_colour] after
    [r] rounds relates them. *)
Definition represents_round (g : graph) (c0 : nat -> list nat) (r : nat) (c : colouring)
  : Prop :=
  forall v w, v < num_vertices g -> w < num_vertices g ->
    (colour_at c v = colour_at c w <-> same_colour g c0 r v w).

(* ================================================================= *)
(** ** Orders and sorting *)

(** Steps 1, 3 and 4: the orders and what the sorts return. *)

Lemma lex_leb_refl : forall a, lex_leb a a = true.
Proof.
  induction a as [| x a IH]; [reflexivity |]. apply lex_leb_cons. now right.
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

Lemma ColourSort_sorted : forall l, Sorted le (ColourSort.sort l).
Proof.
  intros l. apply (Sorted_impl _ (fun x y => is_true (ColourLe.leb x y)));
    [| apply ColourSort.Sorted_sort].
  intros x y H. now apply Nat.leb_le.
Qed.

Lemma SignatureSort_sorted : forall l,
  StronglySorted (fun p q => lex_leb (fst p) (fst q) = true) (SignatureSort.sort l).
Proof.
  intros l. apply SignatureSort.StronglySorted_sort.
  intros p q r. apply lex_leb_trans.
Qed.

Lemma VertexSort_sorted : forall l,
  StronglySorted (fun p q : nat * nat => fst p <= fst q) (VertexSort.sort l).
Proof.
  intros l. apply (StronglySorted_impl _ (fun p q => is_true (VertexLe.leb p q))).
  - intros p q H. now apply Nat.leb_le.
  - apply VertexSort.StronglySorted_sort.
    intros p q r. unfold is_true, VertexLe.leb. rewrite !Nat.leb_le. lia.
Qed.

(* ================================================================= *)
(** ** Step 1: adjacency lists *)

(** Entry [v] of [adj_lists g] is [neighbours g v] ([adj_lists_nth]). *)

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

Lemma take_neighbours_spec : forall v l,
  StronglySorted (fun p q : nat * nat => fst p <= fst q) l ->
  (forall p, In p l -> v <= fst p) ->
  take_neighbours v l = (map snd (filter (fun p => fst p =? v) l),
                  filter (fun p => negb (fst p =? v)) l).
Proof.
  intros v l. induction l as [| [a x] t IH]; intros Hs Hv; [reflexivity |].
  inversion Hs as [| a' t' Ht Hf]; subst. rewrite Forall_forall in Hf.
  cbn [take_neighbours filter fst]. destruct (a =? v) eqn:E.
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

Lemma group_by_vertex_spec : forall cnt v l,
  StronglySorted (fun p q : nat * nat => fst p <= fst q) l ->
  (forall p, In p l -> v <= fst p) ->
  length (group_by_vertex v cnt l) = cnt /\
  forall i, i < cnt ->
    nth i (group_by_vertex v cnt l) [] = map snd (filter (fun p => fst p =? v + i) l).
Proof.
  induction cnt as [| cnt IH]; intros v l Hs Hv; [split; [reflexivity | lia] |].
  cbn [group_by_vertex]. rewrite take_neighbours_spec by assumption.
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

Lemma dedup_after_spec : forall l x,
  Sorted le (x :: l) ->
  StronglySorted lt (dedup_after x l) /\
  (forall y, In y (dedup_after x l) -> x < y) /\
  (forall y, In y (dedup_after x l) \/ x = y <-> In y l \/ x = y).
Proof.
  induction l as [| y t IH]; intros x Hs.
  - split; [constructor |]. split; [intros y [] | reflexivity].
  - inversion Hs as [| x' l' Hs' Hd]; subst. inversion Hd as [| b l'' Hxy]; subst.
    cbn [dedup_after]. destruct (x =? y) eqn:E.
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
  destruct (dedup_after_spec t x Hs) as (H1 & H2 & H3). split.
  - constructor; [exact H1 |]. apply Forall_forall. exact H2.
  - intros y. simpl. specialize (H3 y). tauto.
Qed.

Lemma length_adj_lists : forall g, length (adj_lists g) = num_vertices g.
Proof.
  intros g. unfold adj_lists. rewrite length_map.
  apply (group_by_vertex_spec _ 0); [apply VertexSort_sorted | intros; lia].
Qed.

(** Step 1: entry [v] is [neighbours g v]. Holds on every graph. *)
Lemma adj_lists_nth : forall g v,
  v < num_vertices g -> nth v (adj_lists g) [] = neighbours g v.
Proof.
  intros g v Hv. unfold adj_lists.
  set (F := fun ns => dedup_sorted (ColourSort.sort ns)).
  set (S := VertexSort.sort (directed_edges g)).
  assert (HF : F [] = []) by reflexivity.
  rewrite <- HF at 1. rewrite map_nth.
  destruct (group_by_vertex_spec (num_vertices g) 0 S) as [_ Hnth];
    [apply VertexSort_sorted | intros; lia |].
  rewrite (Hnth v Hv). unfold F. cbn [Nat.add].
  set (X := map snd (filter (fun p => fst p =? v) S)).
  destruct (dedup_sorted_spec (ColourSort.sort X) (ColourSort_sorted X)) as [H1 H2].
  apply StronglySorted_lt_eq; [exact H1 | |].
  - apply StronglySorted_filter, StronglySorted_lt_seq.
  - intros u. rewrite H2. split.
    + intros Hu. apply (Permutation_in _ (Permutation_sym (ColourSort.Permuted_sort X))) in Hu.
      unfold X in Hu. apply in_map_iff in Hu as ([a b] & <- & Hab).
      apply filter_In in Hab as [Hab E]. apply Nat.eqb_eq in E. simpl in E. subst a.
      apply (Permutation_in _ (Permutation_sym (VertexSort.Permuted_sort _))) in Hab.
      apply in_directed_edges in Hab as [[_ Hb] Hab].
      apply in_neighbours_iff. split; [exact Hb |]. now apply adj_iff.
    + intros Hu. apply in_neighbours_iff in Hu as [Hu Ha]. apply adj_iff in Ha.
      apply (Permutation_in _ (ColourSort.Permuted_sort X)).
      unfold X. apply in_map_iff. exists (v, u). split; [reflexivity |].
      apply filter_In. split; [| apply Nat.eqb_refl].
      apply (Permutation_in _ (VertexSort.Permuted_sort _)).
      apply in_directed_edges. auto.
Qed.

(* ================================================================= *)
(** ** Step 2: neighbour colours *)

(** Entry [v] is the colours of [neighbours g v]. *)

Lemma neighbour_colours_spec : forall g c,
  length (neighbour_colours (adj_lists g) c) = num_vertices g /\
  forall v, v < num_vertices g ->
    nth v (neighbour_colours (adj_lists g) c) [] = map (colour_at c) (neighbours g v).
Proof.
  intros g c. unfold neighbour_colours. split.
  - rewrite length_map. apply length_adj_lists.
  - intros v Hv. rewrite <- adj_lists_nth by exact Hv.
    apply (map_nth (map (colour_at c)) (adj_lists g) [] v).
Qed.

(* ================================================================= *)
(** ** Step 3: signatures *)

(** Own colour, then a sorted reordering of the neighbours' colours. *)

(** What the later steps use: the signature of [v] is its colour
    followed by a sorted reordering of its neighbours' colours. *)
Lemma round_signatures_spec : forall g c,
  length c = num_vertices g ->
  length (round_signatures (adj_lists g) c) = num_vertices g /\
  forall v, v < num_vertices g ->
    exists S, nth v (round_signatures (adj_lists g) c) [] = colour_at c v :: S /\
              Sorted le S /\ Permutation S (map (colour_at c) (neighbours g v)).
Proof.
  intros g c Hc. unfold round_signatures, signatures.
  destruct (neighbour_colours_spec g c) as [Hlen Hnth].
  assert (Hl : length c = length (neighbour_colours (adj_lists g) c)) by congruence.
  split.
  - rewrite length_map, length_combine. lia.
  - intros v Hv. exists (ColourSort.sort (map (colour_at c) (neighbours g v))).
    split; [| split; [apply ColourSort_sorted | apply Permutation_sym, ColourSort.Permuted_sort]].
    rewrite (nth_indep _ [] (signature (0, [])))
      by (rewrite length_map, length_combine; lia).
    rewrite map_nth, combine_nth by exact Hl. unfold signature. simpl.
    rewrite Hnth by exact Hv. reflexivity.
Qed.

(* ================================================================= *)
(** ** Step 4: relabelling *)

(** Equal numbers iff equal signatures; numbers [0 .. K-1], all used. *)

Lemma in_index_from : forall (A : Type) (l : list A) i x v d,
  In (x, v) (index_from i l) <-> i <= v < i + length l /\ x = nth (v - i) l d.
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

Lemma index_from_snd : forall (A : Type) (l : list A) i,
  map snd (index_from i l) = seq i (length l).
Proof.
  intros A l. induction l as [| y t IH]; intros i; simpl; [reflexivity |].
  now rewrite IH.
Qed.

Lemma number_classes_spec : forall l prev k,
  StronglySorted (fun p q => lex_leb (fst p) (fst q) = true) l ->
  (forall p, In p l -> lex_leb prev (fst p) = true) ->
  let (out, kf) := number_classes prev k l in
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
    cbn [number_classes].
    set (k' := if list_eq_dec Nat.eq_dec s prev then k else S k).
    assert (Hk1 : k <= k' <= S k)
      by (unfold k'; destruct (list_eq_dec Nat.eq_dec s prev); lia).
    assert (Hk2 : k' = k <-> s = prev)
      by (unfold k'; destruct (list_eq_dec Nat.eq_dec s prev); split; congruence || lia).
    clearbody k'.
    specialize (IH s k' Ht Hf).
    destruct (number_classes s k' t) as [out kf].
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
     (colour_at c v = colour_at c w <-> nth v sigs [] = nth w sigs [])) /\
  (forall v, v < length sigs -> colour_at c v < K) /\
  (forall x, x < K -> exists v, v < length sigs /\ colour_at c v = x).
Proof.
  intros sigs c K E. set (n := length sigs).
  set (T := index_from 0 sigs).
  assert (HT : forall s v, In (s, v) T <-> v < n /\ s = nth v sigs []).
  { intros s v. unfold T. rewrite (in_index_from _ _ _ _ _ []).
    rewrite Nat.sub_0_r. fold n. split; intros [H1 H2]; split; auto; lia. }
  assert (HTs : map snd T = seq 0 n) by apply index_from_snd.
  pose proof (SignatureSort.Permuted_sort T) as HpT.
  pose proof (SignatureSort_sorted T) as HsT.
  unfold relabel in E. fold T in E.
  destruct (SignatureSort.sort T) as [| [s0 v0] rest] eqn:EL.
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
    pose proof (number_classes_spec L s0 0 HsT HL0) as HN.
    destruct (number_classes s0 0 L) as [out kf] eqn:EN.
    destruct HN as (N1 & N2 & N3 & N4 & N5).
    injection E as <- <-.
    set (B := VertexSort.sort (map vertex_and_class out)).
    pose proof (VertexSort.Permuted_sort (map vertex_and_class out)) as HpB. fold B in HpB.
    assert (HB : map fst B = seq 0 n).
    { apply sorted_perm_eq.
      - apply StronglySorted_Sorted. apply StronglySorted_map, VertexSort_sorted.
      - apply StronglySorted_lt_le, StronglySorted_lt_seq.
      - rewrite <- HTs. apply (Permutation_trans (Permutation_map fst (Permutation_sym HpB))).
        rewrite map_map. replace (map (fun x => fst (vertex_and_class x)) out) with (map snd (map fst out))
          by (rewrite map_map; reflexivity).
        rewrite N1. apply Permutation_map. now apply Permutation_sym. }
    assert (HlenB : length B = n)
      by (rewrite <- (length_map fst), HB; apply length_seq).
    assert (Hentry : forall s v x, In ((s, v), x) out -> v < n /\ s = nth v sigs []).
    { intros s v x Hin. apply HT.
      apply (Permutation_in _ (Permutation_sym HpT)). fold L. rewrite <- N1.
      apply in_map_iff. now exists ((s, v), x). }
    assert (Hcol : forall s v x, In ((s, v), x) out -> colour_at (map snd B) v = x).
    { intros s v x Hin. destruct (Hentry s v x Hin) as [Hv Hs].
      set (q := nth v B (0, 0)).
      assert (Hq : In q B) by (apply nth_In; lia).
      assert (Hfq : fst q = v).
      { unfold q. rewrite <- (map_nth fst B (0, 0) v). simpl fst.
        rewrite HB. now apply seq_nth. }
      apply (Permutation_in _ (Permutation_sym HpB)) in Hq.
      apply in_map_iff in Hq as ([[s' v'] x'] & Eq & Hin').
      unfold vertex_and_class in Eq. simpl in Eq.
      assert (v' = v) as -> by (rewrite <- Hfq, <- Eq; reflexivity).
      unfold colour_at. rewrite (nth_indep _ 0 (snd (0, 0))) by (rewrite length_map; lia).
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
    after [r] rounds gives a colouring that represents that round, and the
    number of colour classes. *)
Lemma relabel_represents : forall g c0 r sigs c K,
  relabel sigs = (c, K) -> length sigs = num_vertices g ->
  (forall v w, v < num_vertices g -> w < num_vertices g ->
     (nth v sigs [] = nth w sigs [] <-> same_colour g c0 r v w)) ->
  represents_round g c0 r c /\ length c = num_vertices g /\ K = num_classes g c0 r.
Proof.
  intros g c0 r sigs c K E Hlen Hsig.
  destruct (relabel_spec sigs c K E) as (H1 & H2 & H3 & H4).
  rewrite Hlen in H1, H2, H3, H4.
  assert (Hag : represents_round g c0 r c).
  { intros v w Hv Hw. rewrite H2 by assumption. now apply Hsig. }
  split; [exact Hag |]. split; [exact H1 |].
  unfold num_classes.
  rewrite <- (class_reps_values_length (num_vertices g) (colour_at c) K H3 H4).
  f_equal. apply class_reps_ext. intros i j Hi Hj.
  apply eq_true_iff_eq. rewrite Nat.eqb_eq, same_colourb_iff.
  now apply Hag.
Qed.

(* ================================================================= *)
(** ** One round *)

(** Steps 2 to 4 together: equal signatures iff [same_colour] one round later. *)

(** One round: equal signatures iff [same_colour] one round later. *)
Lemma round_signatures_eq : forall g c0 r c v w,
  length c = num_vertices g -> represents_round g c0 r c ->
  v < num_vertices g -> w < num_vertices g ->
  (nth v (round_signatures (adj_lists g) c) [] = nth w (round_signatures (adj_lists g) c) []
   <-> same_colour g c0 (S r) v w).
Proof.
  intros g c0 r c v w Hc Hag Hv Hw.
  destruct (round_signatures_spec g c Hc) as [_ Hs].
  destruct (Hs v Hv) as (Sv & -> & Hsv & Hpv).
  destruct (Hs w Hw) as (Sw & -> & Hsw & Hpw).
  rewrite same_colour_S.
  assert (Hnb : forall x y, In x (neighbours g v) -> In y (neighbours g w) ->
            (colour_at c x = colour_at c y <-> same_colour g c0 r x y)).
  { intros x y Hx Hy. apply Hag; eapply neighbours_lt; eassumption. }
  split.
  - intros E. injection E as E1 E2. split; [now apply Hag |].
    apply (reorder_match_impl_in _ _ (fun x y => colour_at c x = colour_at c y)).
    + intros x y Hx Hy. now apply Hnb.
    + apply Permutation_map_reorder_match.
      apply (Permutation_trans (Permutation_sym Hpv)). rewrite E2. exact Hpw.
  - intros [H1 H2]. f_equal; [now apply Hag |].
    apply sorted_perm_eq; [exact Hsv | exact Hsw |].
    apply (Permutation_trans Hpv). apply (Permutation_trans (l' := map (colour_at c) (neighbours g w)));
      [| now apply Permutation_sym].
    apply Permutation_map_reorder_match.
    apply (reorder_match_impl_in _ _ (same_colour g c0 r)); [| exact H2].
    intros x y Hx Hy. now apply Hnb.
Qed.

(* ================================================================= *)
(** ** Step 5: rounds with early stop *)

(** The early stop is sound: the round it stops at is stable. *)

Lemma run_rounds_represents : forall g c0 f r c K,
  represents_round g c0 r c -> length c = num_vertices g -> K = num_classes g c0 r ->
  represents_round g c0 (r + f) (run_rounds (adj_lists g) c K f).
Proof.
  intros g c0 f. induction f as [| f IH]; intros r c K Hag Hc HK.
  - simpl. now rewrite Nat.add_0_r.
  - cbn [run_rounds].
    destruct (relabel (round_signatures (adj_lists g) c)) as [c' K'] eqn:E.
    destruct (relabel_represents g c0 (S r) _ c' K' E
                (proj1 (round_signatures_spec g c Hc))
                (fun v w Hv Hw => round_signatures_eq g c0 r c v w Hc Hag Hv Hw))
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

(** The stable colouring is round [n]; the algorithm computes both. *)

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

(** The algorithm computes [same_colour] after [k] rounds. *)
Theorem cr_run_iff : forall g c0 k i j,
  i < num_vertices g -> j < num_vertices g ->
  let c := cr_run g c0 k in
  (colour_at c i = colour_at c j <-> same_colour g c0 k i j).
Proof.
  intros g c0 k i j Hi Hj. cbv zeta. unfold cr_run.
  destruct (relabel (map c0 (seq 0 (num_vertices g)))) as [c K] eqn:E.
  destruct (relabel_represents g c0 0 _ c K E) as (Hag & Hc & HK).
  - now rewrite length_map, length_seq.
  - intros v w Hv Hw. rewrite !nth_map_seq by assumption. reflexivity.
  - exact (run_rounds_represents g c0 k 0 c K Hag Hc HK i j Hi Hj).
Qed.

(** With fuel [n], the algorithm computes the stable colouring. *)
Theorem cr_run_inf_iff : forall g c0 i j,
  i < num_vertices g -> j < num_vertices g ->
  let c := cr_run g c0 (num_vertices g) in
  (colour_at c i = colour_at c j <-> same_colour_inf g c0 i j).
Proof.
  intros g c0 i j Hi Hj. cbv zeta. rewrite cr_run_iff by assumption.
  symmetry. now apply same_colour_inf_iff_n.
Qed.

(* ================================================================= *)
(** ** Distances and checks *)

(** The 0/1 distances at threshold 0 are [CR] and [CR_inf]; the checks inherit the checker's guarantees. *)

Lemma zero_one_within_0 : forall (b : bool), (if b then 0 else 1) <= 0 <-> b = true.
Proof. intros [|]; split; intros; try reflexivity; try discriminate; lia. Qed.

(** The matching theorem: the distance at threshold 0 is the
    relation [CR] on the vertices. *)
Theorem d_cr_iff_CR : forall g k i j,
  i < num_vertices g -> j < num_vertices g ->
  (within (d_cr g k) 0 i j <-> CR g k i j).
Proof.
  intros g k i j Hi Hj. unfold within, d_cr, CR.
  rewrite zero_one_within_0, Nat.eqb_eq. now apply cr_run_iff.
Qed.

Theorem d_cr_inf_iff_CR_inf : forall g i j,
  i < num_vertices g -> j < num_vertices g ->
  (within (d_cr_inf g) 0 i j <-> CR_inf g i j).
Proof.
  intros g i j Hi Hj. unfold within, d_cr_inf, CR_inf.
  rewrite zero_one_within_0, Nat.eqb_eq. now apply cr_run_inf_iff.
Qed.

(** A relation that equals [within (struct_dist s (ds_graph D)) 0] on
    the vertices carries the guarantees of [check_struct]. *)
Section Transfer.
  Variable D : dataset.
  Variable s : graph -> dist.
  Variable R : rel.
  Hypothesis HdR : forall i j, i < num_vertices (ds_graph D) ->
    j < num_vertices (ds_graph D) ->
    (within (struct_dist s (ds_graph D)) 0 i j <-> R i j).

  Lemma transfer_correct :
    match check_struct D s 0 with
    | Fair       => wf_dataset D /\ fair_ds D R
    | Unfair i j => wf_dataset D /\ violation_ds D R i j
    | IllFormed  => ~ wf_dataset D
    end.
  Proof.
    pose proof (check_struct_correct D s 0) as H.
    assert (H1 : sub_on (num_vertices (ds_graph D))
                   (within (struct_dist s (ds_graph D)) 0) R)
      by (intros i j Hi Hj; now apply HdR).
    assert (H2 : sub_on (num_vertices (ds_graph D)) R
                   (within (struct_dist s (ds_graph D)) 0))
      by (intros i j Hi Hj; now apply HdR).
    destruct (check_struct D s 0).
    - exact H.
    - destruct H as [Hwf Hv]. split; [exact Hwf |].
      exact (violation_sub_on _ _ _ _ _ _ H1 Hv).
    - destruct H as [Hwf Hf]. split; [exact Hwf |].
      exact (fair_antitone _ _ _ _ H2 Hf).
  Qed.

  Lemma transfer_complete :
    wf_dataset D -> fair_ds D R -> check_struct D s 0 = Fair.
  Proof.
    intros Hwf Hfair. apply (check_struct_complete _ _ _ Hwf).
    apply (fair_antitone _ _ _ _ (fun i j Hi Hj => proj1 (HdR i j Hi Hj)) Hfair).
  Qed.
End Transfer.

(* ================================================================= *)
(** ** Dropping the attributes (for the check) *)

(** Carries [d_cr_iff_CR] / [d_cr_inf_iff_CR_inf] from [drop_attrs g]
    over to [g], so that the CR guarantees stay stated over [CR g k] /
    [CR_inf g]. *)

Lemma same_colour_same_views : forall g g',
  (forall v, neighbours g v = neighbours g' v) ->
  forall c0 k i j, same_colour g c0 k i j <-> same_colour g' c0 k i j.
Proof.
  intros g g' Hnb c0 k. induction k as [| k IH]; intros i j; [reflexivity |].
  rewrite !same_colour_S, !Hnb, IH. split; intros [H1 H2]; split; auto;
    revert H2; apply reorder_match_impl_in; intros x y _ _; apply IH.
Qed.

Lemma stable_at_same_views : forall g g',
  num_vertices g = num_vertices g' ->
  (forall v, neighbours g v = neighbours g' v) ->
  forall c0 k, stable_at g c0 k <-> stable_at g' c0 k.
Proof.
  intros g g' Hn Hnb c0 k. unfold stable_at. rewrite Hn.
  split; intros H i j Hi Hj; specialize (H i j Hi Hj);
    rewrite !(same_colour_same_views g g' Hnb) in *; exact H.
Qed.

Lemma same_colour_inf_same_views : forall g g',
  num_vertices g = num_vertices g' ->
  (forall v, neighbours g v = neighbours g' v) ->
  forall c0 i j, same_colour_inf g c0 i j <-> same_colour_inf g' c0 i j.
Proof.
  intros g g' Hn Hnb c0 i j. unfold same_colour_inf.
  split; intros (k & Hs & H); exists k;
    rewrite (stable_at_same_views g g' Hn Hnb),
            (same_colour_same_views g g' Hnb) in *; tauto.
Qed.

Theorem CR_drop_attrs : forall g k i j, CR (drop_attrs g) k i j <-> CR g k i j.
Proof.
  intros g k i j. apply same_colour_same_views, neighbours_drop_attrs.
Qed.

Theorem CR_inf_drop_attrs : forall g i j, CR_inf (drop_attrs g) i j <-> CR_inf g i j.
Proof.
  intros g i j. apply same_colour_inf_same_views.
  - apply num_vertices_drop_attrs.
  - apply neighbours_drop_attrs.
Qed.

(** The distances the checks use, on the graph without attributes,
    are [CR] and [CR_inf] of the graph itself. *)
Lemma struct_CR : forall D k i j,
  i < num_vertices (ds_graph D) -> j < num_vertices (ds_graph D) ->
  (within (struct_dist (fun g => d_cr g k) (ds_graph D)) 0 i j <->
   CR (ds_graph D) k i j).
Proof.
  intros D k i j Hi Hj. unfold struct_dist. rewrite <- CR_drop_attrs.
  apply d_cr_iff_CR; now rewrite num_vertices_drop_attrs.
Qed.

Lemma struct_CR_inf : forall D i j,
  i < num_vertices (ds_graph D) -> j < num_vertices (ds_graph D) ->
  (within (struct_dist d_cr_inf (ds_graph D)) 0 i j <-> CR_inf (ds_graph D) i j).
Proof.
  intros D i j Hi Hj. unfold struct_dist. rewrite <- CR_inf_drop_attrs.
  apply d_cr_inf_iff_CR_inf; now rewrite num_vertices_drop_attrs.
Qed.

(** One guarantee per verdict, stated over [CR]. *)
Theorem check_cr_correct : forall D k,
  match check_cr D k with
  | Fair       => wf_dataset D /\ fair_ds D (CR (ds_graph D) k)
  | Unfair i j => wf_dataset D /\
                  violation_ds D (CR (ds_graph D) k) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D k. apply transfer_correct. intros i j Hi Hj. exact (struct_CR D k i j Hi Hj).
Qed.

(** Completeness on well-formed input, stated over [CR]. *)
Theorem check_cr_complete : forall D k,
  wf_dataset D -> fair_ds D (CR (ds_graph D) k) ->
  check_cr D k = Fair.
Proof.
  intros D k. apply transfer_complete. intros i j Hi Hj. exact (struct_CR D k i j Hi Hj).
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
  intros D. apply transfer_correct. intros i j Hi Hj. exact (struct_CR_inf D i j Hi Hj).
Qed.

(** Completeness on well-formed input, stated over [CR_inf]. *)
Theorem check_cr_inf_complete : forall D,
  wf_dataset D -> fair_ds D (CR_inf (ds_graph D)) ->
  check_cr_inf D = Fair.
Proof.
  intros D. apply transfer_complete. intros i j Hi Hj. exact (struct_CR_inf D i j Hi Hj).
Qed.
