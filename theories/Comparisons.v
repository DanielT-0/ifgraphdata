(** * Comparisons

    When fairness under one similarity relation implies fairness
    under another. Part B has four parts:
    - Fairness and the equivalence closure: fairness for a relation
      is fairness for its closure, an implication between fairness
      notions holds for every labelling iff one relation lies inside
      the closure of the other, and when some label for a new vertex
      keeps a labelling fair;
    - The structural chain: same neighbours, automorphisms, the stable
      colouring and the rounds of colour refinement, each inside the
      next, every step strict, and what a pass of the stable check
      proves about automorphisms;
    - Attribute-based against structural notions: with only the
      attributes varied on a fixed graph, neither kind of fairness
      implies the other;
    - Adding a vertex: under a relation that stays the same on the old
      vertices fairness after implies fairness before and violations
      persist, as for attribute-based relations, and for these some
      label for the new vertex keeps the dataset fair iff the old
      vertices near it carry one label; under colour refinement
      adding a vertex can turn fair into unfair and back.

    Part A holds the trusted definitions that the statements of this
    file use and that no earlier file defines:
    - relations: [eq_closure], [rel_dec], [same_nbrs];
    - graphs that differ in their attributes: [only_attrs_differ];
    - adding a vertex: [add_vertex].
    Part B is proved.

    Names of relations: two general relations are [R] and [R']. *)

From Stdlib Require Import Arith Bool List Lia Permutation.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness.
From IFGraphData.AttributeNotions Require Import Attribute.
From IFGraphData.StructuralNotions Require Import Structural Automorphism.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(* ================================================================= *)
(** ** Relations *)

(** Inputs: [n]: number of vertices; [R]: relation. The equivalence
    closure of [R] on the vertices: the smallest equivalence on
    [i, j < n] that contains [R] there. Two vertices are related iff
    a chain of [R]-pairs, each read in either direction, joins them. *)
Inductive eq_closure (n : nat) (R : rel) : rel :=
| ec_base  : forall i j, i < n -> j < n -> R i j -> eq_closure n R i j
| ec_refl  : forall i, i < n -> eq_closure n R i i
| ec_sym   : forall i j, eq_closure n R i j -> eq_closure n R j i
| ec_trans : forall i j k,
    eq_closure n R i j -> eq_closure n R j k -> eq_closure n R i k.

(** Inputs: [n]: number of vertices; [R]: relation. [R] is decidable
    on the vertices: some boolean test agrees with it on [i, j < n].
    Used as a hypothesis only. *)
Definition rel_dec (n : nat) (R : rel) : Prop :=
  exists Rb : nat -> nat -> bool,
    forall i j, i < n -> j < n -> (Rb i j = true <-> R i j).

(** Inputs: [g]: graph; [i], [j]: vertices (via [rel]). [i] and [j]
    have the same neighbours apart from each other:
    N(i) without [j] equals N(j) without [i]. *)
Definition same_nbrs (g : graph) : rel := fun i j =>
  forall v, v < num_vertices g ->
    ((adj g i v = true /\ v <> j) <-> (adj g j v = true /\ v <> i)).

(* ================================================================= *)
(** ** Graphs that differ in their attributes *)

(** Inputs: [g], [g']: graphs. Only the attributes differ: [g'] has the
    same edges, vertices and dimension as [g], and is well-formed. *)
Definition only_attrs_differ (g g' : graph) : Prop :=
  edges g' = edges g /\ num_vertices g' = num_vertices g /\ dim g' = dim g /\
  wf_graph g'.

(* ================================================================= *)
(** ** Adding a vertex *)

(** Inputs: [D]: dataset; [x]: attribute vector of the new vertex;
    [l]: its label; [nbrs]: the old vertices it is joined to. The new
    vertex gets the number [n] (the old number of vertices). *)
Definition add_vertex (D : dataset) (x : list nat) (l : nat) (nbrs : list nat) : dataset :=
  let g := ds_graph D in
  {| ds_graph := {| dim := dim g; vertex_attrs := vertex_attrs g ++ [x];
                    edges := edges g ++ map (fun u => (num_vertices g, u)) nbrs |};
     ds_labels := ds_labels D ++ [l] |}.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* Imported only after Part A: an untrusted file in scope while the
   trusted definitions are read could shadow a name or a notation. *)
From IFGraphData.Core Require Import Checker CheckerProof.
From IFGraphData.StructuralNotions Require Import CRLists CRSpec CRAlgorithm CRAlgorithmProof.

(* ================================================================= *)
(* ================================================================= *)
(** * Fairness and the equivalence closure *)

(* ================================================================= *)
(** ** The equivalence closure *)

Lemma eq_closure_bounded : forall n R i j,
  eq_closure n R i j -> i < n /\ j < n.
Proof. intros n R i j H. induction H; tauto. Qed.

Lemma eq_closure_equiv_on : forall n R, equiv_on n (eq_closure n R).
Proof.
  intros n R. repeat split.
  - intros i Hi. now apply ec_refl.
  - intros i j _ _ H. now apply ec_sym.
  - intros i j k _ _ _ H1 H2. now apply (ec_trans _ _ i j k).
Qed.

(** A larger relation on the vertices has a larger closure. *)
Lemma eq_closure_mono : forall n R R',
  sub_on n R R' -> forall i j, eq_closure n R i j -> eq_closure n R' i j.
Proof.
  intros n R R' Hsub i j H. induction H.
  - apply ec_base; auto.
  - now apply ec_refl.
  - now apply ec_sym.
  - now apply (ec_trans _ _ i j k).
Qed.

Lemma eq_closure_ext : forall n R R',
  (forall i j, i < n -> j < n -> (R i j <-> R' i j)) ->
  forall i j, eq_closure n R i j <-> eq_closure n R' i j.
Proof.
  intros n R R' H i j. split; apply eq_closure_mono;
    intros a b Ha Hb; apply H; auto.
Qed.

(** The closure of an equivalence is the equivalence itself. *)
Lemma eq_closure_equiv : forall n R i j,
  equiv_on n R -> i < n -> j < n -> (eq_closure n R i j <-> R i j).
Proof.
  intros n R i j (Hr & Hs & Ht) Hi Hj. split; [| intros H; now apply ec_base].
  intros H. clear Hi Hj. induction H as [| | i j H IH | i j k H1 IH1 H2 IH2].
  - assumption.
  - now apply Hr.
  - destruct (eq_closure_bounded _ _ _ _ H). now apply Hs.
  - destruct (eq_closure_bounded _ _ _ _ H1), (eq_closure_bounded _ _ _ _ H2).
    now apply (Ht i j k).
Qed.

(** Fairness for [R] is fairness for its equivalence closure. *)
Theorem fair_eq_closure : forall n l R,
  fair n l R <-> fair n l (eq_closure n R).
Proof.
  intros n l R. split.
  - intros Hf i j _ _ H. induction H as [| | | i j k _ IH1 _ IH2]; auto.
    congruence.
  - intros Hf i j Hi Hj H. apply Hf; auto. now apply ec_base.
Qed.

(* ================================================================= *)
(** ** Deciding the closure

    For a decidable relation the closure is decidable: a class number
    per vertex, computed by merging the classes of every related pair
    in turn (no efficiency intended; used only inside proofs). *)

(** Merge the class of [snd p] into the class of [fst p]. *)
Definition merge (c : nat -> nat) (p : nat * nat) : nat -> nat :=
  fun w => if c w =? c (snd p) then c (fst p) else c w.

Fixpoint merge_all (c : nat -> nat) (P : list (nat * nat)) : nat -> nat :=
  match P with
  | [] => c
  | p :: P' => merge_all (merge c p) P'
  end.

(** The pairs of vertices the test relates. *)
Definition rel_pairs (n : nat) (Rb : nat -> nat -> bool) : list (nat * nat) :=
  filter (fun p => Rb (fst p) (snd p)) (list_prod (seq 0 n) (seq 0 n)).

(** One class number per vertex. *)
Definition closure_class (n : nat) (Rb : nat -> nat -> bool) : nat -> nat :=
  merge_all (fun v => v) (rel_pairs n Rb).

Lemma eq_closure_empty : forall n x y, x < n -> y < n ->
  (x = y <-> eq_closure n (fun _ _ => False) x y).
Proof.
  intros n x y Hx Hy. split; [intros <-; now apply ec_refl |].
  intros H. clear Hx Hy. induction H; [contradiction | reflexivity | congruence | congruence].
Qed.

(** Adding one pair [(u, v)] to a relation. *)
Lemma eq_closure_add : forall n Q u v x y,
  u < n -> v < n ->
  let E := eq_closure n Q in
  (eq_closure n (fun a b => Q a b \/ (a, b) = (u, v)) x y <->
   E x y \/ (E x u /\ E v y) \/ (E x v /\ E u y)).
Proof.
  intros n Q u v x y Hu Hv E. subst E. split.
  - intros H. induction H as [i j Hi Hj [HQ | Huv] | i Hi | i j _ IH
                             | i j k _ IH1 _ IH2].
    + left. now apply ec_base.
    + injection Huv as -> ->. right. left. split; now apply ec_refl.
    + left. now apply ec_refl.
    + destruct IH as [H | [[H1 H2] | [H1 H2]]].
      * left. now apply ec_sym.
      * right. right. split; now apply ec_sym.
      * right. left. split; now apply ec_sym.
    + destruct IH1 as [A | [[A1 A2] | [A1 A2]]], IH2 as [B | [[B1 B2] | [B1 B2]]];
        first [ left; solve [eauto using ec_trans, ec_sym]
              | right; left; split; solve [eauto using ec_trans, ec_sym]
              | right; right; split; solve [eauto using ec_trans, ec_sym] ].
  - assert (Hsub : forall a b, eq_closure n Q a b ->
                     eq_closure n (fun a b => Q a b \/ (a, b) = (u, v)) a b)
      by (apply eq_closure_mono; intros a b _ _ H; now left).
    assert (Huv : eq_closure n (fun a b => Q a b \/ (a, b) = (u, v)) u v)
      by (apply ec_base; auto).
    intros [H | [[H1 H2] | [H1 H2]]].
    + now apply Hsub.
    + apply (ec_trans _ _ x u y); [now apply Hsub |].
      apply (ec_trans _ _ u v y); [exact Huv | now apply Hsub].
    + apply (ec_trans _ _ x v y); [now apply Hsub |].
      apply (ec_trans _ _ v u y); [now apply ec_sym | now apply Hsub].
Qed.

Lemma merge_spec : forall n (E : rel) c u v,
  u < n -> v < n ->
  (forall x y, x < n -> y < n -> (c x = c y <-> E x y)) ->
  forall x y, x < n -> y < n ->
  (merge c (u, v) x = merge c (u, v) y <->
   E x y \/ (E x u /\ E v y) \/ (E x v /\ E u y)).
Proof.
  intros n E c u v Hu Hv Hc x y Hx Hy.
  rewrite <- (Hc x y Hx Hy), <- (Hc x u Hx Hu), <- (Hc v y Hv Hy),
          <- (Hc x v Hx Hv), <- (Hc u y Hu Hy).
  unfold merge. simpl.
  destruct (Nat.eqb_spec (c x) (c v)), (Nat.eqb_spec (c y) (c v));
    split; intros; intuition congruence.
Qed.

Lemma merge_all_spec : forall n P (Q : rel) c,
  (forall p, In p P -> fst p < n /\ snd p < n) ->
  (forall x y, x < n -> y < n -> (c x = c y <-> eq_closure n Q x y)) ->
  forall x y, x < n -> y < n ->
  (merge_all c P x = merge_all c P y <->
   eq_closure n (fun a b => Q a b \/ In (a, b) P) x y).
Proof.
  intros n P. induction P as [| [u v] P IH]; intros Q c HP Hc x y Hx Hy; simpl.
  - rewrite (Hc x y Hx Hy). apply eq_closure_ext. intros. tauto.
  - destruct (HP (u, v) (or_introl eq_refl)) as [Hu Hv]. simpl in Hu, Hv.
    rewrite (IH (fun a b => Q a b \/ (a, b) = (u, v)) (merge c (u, v))).
    + apply eq_closure_ext. intros a b _ _. split; intros H; intuition congruence.
    + intros p Hp. apply HP. now right.
    + intros a b Ha Hb. rewrite eq_closure_add by assumption.
      now apply (merge_spec n (eq_closure n Q)).
    + exact Hx.
    + exact Hy.
Qed.

(** The class numbers decide the closure. *)
Lemma closure_class_spec : forall n (R : rel) Rb,
  (forall i j, i < n -> j < n -> (Rb i j = true <-> R i j)) ->
  forall i j, i < n -> j < n ->
  (closure_class n Rb i = closure_class n Rb j <-> eq_closure n R i j).
Proof.
  intros n R Rb HRb i j Hi Hj. unfold closure_class.
  rewrite (merge_all_spec n (rel_pairs n Rb) (fun _ _ => False)).
  - apply eq_closure_ext. intros a b Ha Hb.
    unfold rel_pairs. rewrite filter_In, in_prod_iff, !in_seq. simpl.
    rewrite <- (HRb a b Ha Hb). split; [tauto |]. intros H. right. repeat split; auto; lia.
  - intros p Hp. unfold rel_pairs in Hp. apply filter_In in Hp as [Hp _].
    destruct p as [a b]. apply in_prod_iff in Hp as [Ha Hb].
    apply in_seq in Ha, Hb. simpl. lia.
  - intros x y Hx Hy. now apply eq_closure_empty.
  - exact Hi.
  - exact Hj.
Qed.

(* ================================================================= *)
(** ** Implications between fairness notions *)

(** Fairness for [R] implies fairness for [R'], for every
    labelling, iff [R'] lies inside the closure of [R]. *)
Theorem fair_implies_iff_sub_closure : forall n R R',
  rel_dec n R ->
  ((forall l, fair n l R -> fair n l R') <-> sub_on n R' (eq_closure n R)).
Proof.
  intros n R R' [Rb HRb]. split.
  - intros H i j Hi Hj HR'.
    assert (Hfair : fair n (closure_class n Rb) R).
    { intros a b Ha Hb HR. apply (closure_class_spec n R Rb HRb a b Ha Hb).
      now apply ec_base. }
    apply (closure_class_spec n R Rb HRb i j Hi Hj).
    exact (H _ Hfair i j Hi Hj HR').
  - intros Hsub l Hf. apply (fair_antitone _ _ _ _ Hsub).
    exact (proj1 (fair_eq_closure n l R) Hf).
Qed.

(** A pair outside the closure separates the two notions. *)
Corollary fair_separation : forall n R R' i j,
  rel_dec n R -> i < n -> j < n -> R' i j -> ~ eq_closure n R i j ->
  exists l, fair n l R /\ ~ fair n l R'.
Proof.
  intros n R R' i j [Rb HRb] Hi Hj HR' Hnot.
  exists (closure_class n Rb). split.
  - intros a b Ha Hb HR. apply (closure_class_spec n R Rb HRb a b Ha Hb).
    now apply ec_base.
  - intros Hf. apply Hnot. apply (closure_class_spec n R Rb HRb i j Hi Hj).
    exact (Hf i j Hi Hj HR').
Qed.

Lemma rel_dec_within : forall n d eps, rel_dec n (within d eps).
Proof.
  intros n d eps. exists (fun i j => d i j <=? eps).
  intros i j _ _. unfold within. apply Nat.leb_le.
Qed.

Lemma rel_dec_CR : forall n g k, rel_dec n (CR g k).
Proof.
  intros n g k. exists (same_colourb g (fun _ => []) k).
  intros i j _ _. apply same_colourb_iff.
Qed.

(* ================================================================= *)
(** ** Labelling a new vertex

    The old vertices are [0 .. n-1], the new vertex is [n]. A relation
    on [S n] vertices restricts to the old ones by reading it there. *)

Lemma fair_ext : forall n l l' R,
  (forall v, v < n -> l v = l' v) -> fair n l R -> fair n l' R.
Proof.
  intros n l l' R Hl Hf i j Hi Hj H. rewrite <- !Hl by assumption. now apply Hf.
Qed.

Lemma fair_rel_ext : forall n l R R',
  (forall i j, i < n -> j < n -> (R i j <-> R' i j)) -> (fair n l R <-> fair n l R').
Proof. intros n l R R' H. split; apply fair_antitone; intros i j Hi Hj; apply H; auto. Qed.

(** Some label for the new vertex keeps the labelling fair iff it is
    fair on the old vertices and all old vertices related to the new
    one, in either direction, carry one label. *)
Theorem fair_new_vertex_iff : forall n l R,
  rel_dec (S n) R ->
  (exists lv, fair (S n) (fun v => if v =? n then lv else l v) R) <->
  fair n l R /\
  (forall i j, i < n -> j < n -> (R i n \/ R n i) -> (R j n \/ R n j) -> l i = l j).
Proof.
  intros n l R [Rb HRb].
  assert (Hold : forall v, v < n -> (v =? n) = false) by (intros v Hv; apply Nat.eqb_neq; lia).
  split.
  - intros (lv & Hf).
    assert (Hn : forall i, i < n -> (R i n \/ R n i) -> l i = lv).
    { intros i Hi [H | H].
      - specialize (Hf i n ltac:(lia) ltac:(lia) H). cbv beta in Hf.
        now rewrite Nat.eqb_refl, (Hold i Hi) in Hf.
      - specialize (Hf n i ltac:(lia) ltac:(lia) H). cbv beta in Hf.
        now rewrite Nat.eqb_refl, (Hold i Hi) in Hf. }
    split.
    + intros i j Hi Hj H. specialize (Hf i j ltac:(lia) ltac:(lia) H). cbv beta in Hf.
      now rewrite !Hold in Hf.
    + intros i j Hi Hj Hin Hjn. now rewrite (Hn i Hi Hin), (Hn j Hj Hjn).
  - intros [Hf Hsame].
    set (near := fun i => Rb i n || Rb n i).
    assert (Hnear : forall i, i < n -> (near i = true <-> R i n \/ R n i)).
    { intros i Hi. unfold near. rewrite orb_true_iff, !HRb by lia. reflexivity. }
    set (lv := match find near (seq 0 n) with Some i => l i | None => 0 end).
    assert (Hlv : forall i, i < n -> (R i n \/ R n i) -> l i = lv).
    { intros i Hi Hin. unfold lv. destruct (find near (seq 0 n)) as [i0 |] eqn:E.
      - apply find_some in E as [Hi0 E]. apply in_seq in Hi0.
        apply Hsame; [exact Hi | lia | exact Hin |]. apply Hnear; [lia | exact E].
      - exfalso. assert (Hf' : near i = false) by (apply (find_none _ _ E); apply in_seq; lia).
        apply Hnear in Hin; [congruence | exact Hi]. }
    exists lv. intros a b Ha Hb H.
    destruct (Nat.eqb_spec a n), (Nat.eqb_spec b n); subst.
    + reflexivity.
    + symmetry. apply Hlv; [lia | now right].
    + apply Hlv; [lia | now left].
    + apply Hf; [lia | lia | exact H].
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * The structural chain *)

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

(** The centre has degree 3, a leaf degree 1, so they differ after
    one round. *)
Lemma star_not_CR_1_0_1 : ~ CR g_star 1 0 1.
Proof. intros H. apply CR_1_degree in H. vm_compute in H. discriminate. Qed.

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

Lemma in_triangleb_spec : forall g u, reflect (in_triangle g u) (in_triangleb g u).
Proof. intros g u. apply iff_reflect. symmetry. apply in_triangleb_iff. Qed.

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

Lemma CR_0_strict : forall k, 1 <= k -> exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ CR g 0 i j /\ ~ CR g k i j.
Proof.
  intros k Hk. exists g_star, 0, 1.
  refine (conj _ (conj _ (conj (CR_0 _ _ _) _))); [cbn; lia | cbn; lia |].
  intros H. apply star_not_CR_1_0_1.
  apply (CR_refines_le g_star 1 k Hk); [cbn; lia | cbn; lia | exact H].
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
     CR g k i j /\ ~ CR g (S k) i j) /\
  (1 <= k -> exists g i j, i < num_vertices g /\ j < num_vertices g /\
     CR g 0 i j /\ ~ CR g k i j).
Proof.
  intros k. exact (conj same_nbrs_strict (conj Aut_strict (conj CR_inf_strict
    (conj (CR_S_strict k) (conj (CR_rounds_strict k) (CR_0_strict k)))))).
Qed.

(** For every round some labelling is fair after one more round and
    not after this one. *)
Corollary CR_rounds_strict_fair : forall k, exists g l,
  fair (num_vertices g) l (CR g (S k)) /\ ~ fair (num_vertices g) l (CR g k).
Proof.
  intros k. destruct (CR_rounds_strict k) as (g & i & j & Hi & Hj & H1 & H2).
  assert (Hc : ~ eq_closure (num_vertices g) (CR g (S k)) i j).
  { intros H. apply H2. now apply (eq_closure_equiv _ _ i j (CR_equiv g (S k))). }
  destruct (fair_separation _ _ _ i j (rel_dec_CR _ g (S k)) Hi Hj H1 Hc) as (l & Hl).
  now exists g, l.
Qed.

(* ================================================================= *)
(** ** What a pass of the stable check proves about [Aut] *)

Corollary check_cr_inf_proves_Aut_fair : forall D,
  check_cr_inf D = Fair -> wf_dataset D /\ fair_ds D (Aut (ds_graph D)).
Proof.
  intros D H. pose proof (check_cr_inf_correct D) as C. rewrite H in C.
  destruct C as [Hwf Hf]. split; [exact Hwf |].
  exact (fair_antitone _ _ _ _ (Aut_sub_CR_inf _) Hf).
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * Attribute-based against structural notions

    On a fixed graph [g] only the attributes vary: [g'] is [g] with
    other attributes. The structural relation is
    [within (struct_dist s g') es], the attribute-based one
    [within (attr_dist f g') ea]. *)

(* ================================================================= *)
(** ** Changing the attributes *)

Lemma map_const_repeat : forall (A B : Type) (b : B) (l : list A),
  map (fun _ => b) l = repeat b (length l).
Proof. intros A B b l. induction l as [| a l IH]; simpl; [reflexivity | now rewrite IH]. Qed.

(** The structural distance does not change with the attributes. *)
Lemma struct_dist_same_edges : forall s g g',
  only_attrs_differ g g' -> struct_dist s g' = struct_dist s g.
Proof.
  intros s g g' (He & Hn & _ & _). unfold struct_dist, drop_attrs.
  rewrite He, !map_const_repeat. unfold num_vertices in Hn. now rewrite Hn.
Qed.

(** [g] with the attribute vector [a v] at each vertex [v]. *)
Definition with_attrs (g : graph) (a : nat -> list nat) : graph :=
  {| dim := dim g; vertex_attrs := map a (seq 0 (num_vertices g)); edges := edges g |}.

Lemma with_attrs_only_attrs_differ : forall g a,
  wf_graph g -> (forall v, v < num_vertices g -> length (a v) = dim g) ->
  only_attrs_differ g (with_attrs g a).
Proof.
  intros g a [_ Hb] Ha.
  assert (Hn : num_vertices (with_attrs g a) = num_vertices g)
    by (unfold with_attrs, num_vertices; simpl; now rewrite length_map, length_seq).
  refine (conj eq_refl (conj Hn (conj eq_refl _))). split.
  - intros v Hv. simpl in Hv. apply in_map_iff in Hv as (u & <- & Hu).
    apply in_seq in Hu. apply Ha. lia.
  - intros i j Hij. rewrite Hn. now apply Hb.
Qed.

Lemma attr_with_attrs : forall g a v,
  v < num_vertices g -> attr (with_attrs g a) v = a v.
Proof. intros g a v Hv. unfold attr. simpl. now apply nth_map_seq. Qed.

(* ================================================================= *)
(** ** Neither kind implies the other *)

(** Structural fairness does not imply attribute-based fairness: if
    some vector is within [ea] of itself and the closure of the
    structural relation does not join [i] and [j], some attributes and
    labels are fair under the structural relation and not under the
    attribute-based one. *)
Theorem struct_not_implies_attr : forall s f g es ea x i j,
  wf_graph g -> length x = dim g -> f x x <= ea ->
  i < num_vertices g -> j < num_vertices g ->
  ~ eq_closure (num_vertices g) (within (struct_dist s g) es) i j ->
  exists g' l, only_attrs_differ g g' /\
    fair (num_vertices g) l (within (struct_dist s g') es) /\
    ~ fair (num_vertices g) l (within (attr_dist f g') ea).
Proof.
  intros s f g es ea x i j Hwf Hx Hf Hi Hj Hnot.
  assert (Hg' : only_attrs_differ g (with_attrs g (fun _ => x)))
    by (apply with_attrs_only_attrs_differ; auto).
  rewrite <- (struct_dist_same_edges s g _ Hg') in Hnot.
  assert (Hij : within (attr_dist f (with_attrs g (fun _ => x))) ea i j)
    by (unfold within, attr_dist; rewrite !attr_with_attrs by assumption; exact Hf).
  destruct (fair_separation _ _ _ i j (rel_dec_within _ _ _) Hi Hj Hij Hnot) as (l & Hl).
  now exists (with_attrs g (fun _ => x)), l.
Qed.

(** Attribute-based fairness does not imply structural fairness: if
    two vectors are more than [ea] apart in both directions and the
    structural relation relates two distinct vertices, some attributes
    and labels are fair under the attribute-based relation and not
    under the structural one. *)
Theorem attr_not_implies_struct : forall s f g es ea x y i j,
  wf_graph g -> length x = dim g -> length y = dim g ->
  ea < f x y -> ea < f y x ->
  i < num_vertices g -> j < num_vertices g -> i <> j ->
  within (struct_dist s g) es i j ->
  exists g' l, only_attrs_differ g g' /\
    fair (num_vertices g) l (within (attr_dist f g') ea) /\
    ~ fair (num_vertices g) l (within (struct_dist s g') es).
Proof.
  intros s f g es ea x y i j Hwf Hx Hy Hxy Hyx Hi Hj Hij Hs.
  set (a := fun v => if v =? i then y else x).
  assert (Hg' : only_attrs_differ g (with_attrs g a)).
  { apply with_attrs_only_attrs_differ; [exact Hwf |].
    intros v _. unfold a. now destruct (v =? i). }
  exists (with_attrs g a), (fun v => if v =? i then 1 else 0).
  split; [exact Hg' | split].
  - intros u v Hu Hv H. unfold within, attr_dist in H.
    rewrite !attr_with_attrs in H by assumption. unfold a in H.
    destruct (u =? i), (v =? i); try reflexivity; lia.
  - rewrite (struct_dist_same_edges s g _ Hg'). intros H.
    specialize (H i j Hi Hj Hs). cbv beta in H.
    rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq j i) (not_eq_sym Hij)) in H.
    discriminate.
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * Adding a vertex *)

(* ================================================================= *)
(** ** Relations that stay the same on the old vertices *)

Section AddVertex.
  Variable D : dataset.
  Variable x : list nat.
  Variable l : nat.
  Variable nbrs : list nat.

  Let g := ds_graph D.
  Let g' := ds_graph (add_vertex D x l nbrs).

  Lemma num_vertices_add_vertex : num_vertices g' = S (num_vertices g).
  Proof.
    unfold g', g, num_vertices. simpl. rewrite length_app. simpl. lia.
  Qed.

  Lemma attr_add_vertex_old : forall i, i < num_vertices g -> attr g' i = attr g i.
  Proof. intros i Hi. unfold attr, g'. simpl. now apply app_nth1. Qed.

  Lemma attr_add_vertex_new : attr g' (num_vertices g) = x.
  Proof. unfold attr, g', g, num_vertices. simpl. now rewrite nth_middle. Qed.

  Lemma label_add_vertex_old : forall i,
    wf_dataset D -> i < num_vertices g -> label (add_vertex D x l nbrs) i = label D i.
  Proof.
    intros i [_ Hl] Hi. unfold label. simpl. apply app_nth1. unfold g in Hi. lia.
  Qed.

  Lemma label_add_vertex_new :
    wf_dataset D -> label (add_vertex D x l nbrs) (num_vertices g) = l.
  Proof.
    intros [_ Hl]. unfold label, g. simpl. rewrite <- Hl. apply nth_middle.
  Qed.

  (** The old pairs keep their attribute-based distance. *)
  Lemma attr_dist_add_vertex : forall f i j,
    i < num_vertices g -> j < num_vertices g ->
    attr_dist f g' i j = attr_dist f g i j.
  Proof.
    intros f i j Hi Hj. unfold attr_dist. now rewrite !attr_add_vertex_old.
  Qed.

  (** A relation that is unchanged on the old vertices: fairness after
      adding the vertex implies fairness before, and a violation before
      stays a violation after. *)
  Theorem fair_add_vertex_restrict : forall (R R' : rel),
    wf_dataset D ->
    (forall i j, i < num_vertices g -> j < num_vertices g -> (R' i j <-> R i j)) ->
    fair_ds (add_vertex D x l nbrs) R' -> fair_ds D R.
  Proof.
    intros R R' Hwf HR Hf i j Hi Hj H.
    rewrite <- !(label_add_vertex_old _ Hwf) by assumption.
    pose proof num_vertices_add_vertex as Hn. unfold g, g' in *.
    apply Hf; [lia | lia | now apply HR].
  Qed.

  Theorem violation_add_vertex_extend : forall (R R' : rel) i j,
    wf_dataset D ->
    (forall i j, i < num_vertices g -> j < num_vertices g -> (R' i j <-> R i j)) ->
    violation_ds D R i j -> violation_ds (add_vertex D x l nbrs) R' i j.
  Proof.
    intros R R' i j Hwf HR (Hi & Hj & H & Hne).
    pose proof num_vertices_add_vertex as Hn. unfold g, g' in *.
    unfold violation_ds, violation.
    rewrite !(label_add_vertex_old _ Hwf) by assumption.
    repeat split; try lia; try exact Hne; now apply HR.
  Qed.

  (** For an attribute-based relation. *)
  Corollary fair_add_vertex_attr : forall f eps,
    wf_dataset D -> fair_ds (add_vertex D x l nbrs) (within (attr_dist f g') eps) ->
    fair_ds D (within (attr_dist f g) eps).
  Proof.
    intros f eps Hwf. apply fair_add_vertex_restrict; [exact Hwf |].
    intros i j Hi Hj. unfold within. now rewrite attr_dist_add_vertex.
  Qed.

  Corollary violation_add_vertex_attr : forall f eps i j,
    wf_dataset D -> violation_ds D (within (attr_dist f g) eps) i j ->
    violation_ds (add_vertex D x l nbrs) (within (attr_dist f g') eps) i j.
  Proof.
    intros f eps i j Hwf. apply violation_add_vertex_extend; [exact Hwf |].
    intros a b Ha Hb. unfold within. now rewrite attr_dist_add_vertex.
  Qed.

End AddVertex.

(** Some label for the new vertex keeps an attribute-based relation
    fair iff the old dataset is fair under it and all old vertices
    within [eps] of the new vector, in either direction, carry one
    label. *)
Corollary fair_add_vertex_attr_iff : forall D x nbrs f eps,
  wf_dataset D ->
  let g := ds_graph D in
  let near v := f (attr g v) x <= eps \/ f x (attr g v) <= eps in
  ((exists lv, fair_ds (add_vertex D x lv nbrs)
                 (within (attr_dist f (ds_graph (add_vertex D x lv nbrs))) eps)) <->
   fair_ds D (within (attr_dist f g) eps) /\
   (forall i j, i < num_vertices g -> j < num_vertices g -> near i -> near j ->
      label D i = label D j)).
Proof.
  intros D x nbrs f eps Hwf. cbv zeta.
  pose (n := num_vertices (ds_graph D)).
  pose (R := within (attr_dist f (ds_graph (add_vertex D x 0 nbrs))) eps).
  assert (HR : forall lv,
            within (attr_dist f (ds_graph (add_vertex D x lv nbrs))) eps = R) by reflexivity.
  assert (Hn : forall lv, num_vertices (ds_graph (add_vertex D x lv nbrs)) = S n)
    by (intros lv; apply num_vertices_add_vertex).
  assert (Hlab : forall lv v, v < S n ->
            label (add_vertex D x lv nbrs) v = if v =? n then lv else label D v).
  { intros lv v Hv. destruct (Nat.eqb_spec v n) as [-> | Hne].
    - now apply label_add_vertex_new.
    - apply label_add_vertex_old; [exact Hwf | unfold n in Hv; lia]. }
  assert (Hold : forall i j, i < n -> j < n ->
            (R i j <-> within (attr_dist f (ds_graph D)) eps i j)).
  { intros i j Hi Hj. unfold R, within. now rewrite (attr_dist_add_vertex D x 0 nbrs). }
  assert (Hnew : forall i, i < n -> ((R i n \/ R n i) <->
            (f (attr (ds_graph D) i) x <= eps \/ f x (attr (ds_graph D) i) <= eps))).
  { intros i Hi. unfold R, within, attr_dist, n.
    rewrite (attr_add_vertex_old D x 0 nbrs i Hi), (attr_add_vertex_new D x 0 nbrs).
    reflexivity. }
  pose proof (fair_new_vertex_iff n (label D) R (rel_dec_within _ _ _)) as Hiff.
  unfold fair_ds. fold n. split.
  - intros (lv & Hf). rewrite HR, Hn in Hf.
    destruct (proj1 Hiff (ex_intro _ lv (fair_ext _ _ _ _ (Hlab lv) Hf))) as [H1 H2].
    split; [exact (proj1 (fair_rel_ext n (label D) R _ Hold) H1) |].
    intros i j Hi Hj Hni Hnj.
    exact (H2 i j Hi Hj (proj2 (Hnew i Hi) Hni) (proj2 (Hnew j Hj) Hnj)).
  - intros [Hf Hsame].
    destruct (proj2 Hiff) as (lv & Hlv).
    { split; [exact (proj2 (fair_rel_ext n (label D) R _ Hold) Hf) |].
      intros i j Hi Hj Hni Hnj.
      exact (Hsame i j Hi Hj (proj1 (Hnew i Hi) Hni) (proj1 (Hnew j Hj) Hnj)). }
    exists lv. rewrite HR, Hn.
    exact (fair_ext _ _ _ _ (fun v Hv => eq_sym (Hlab lv v Hv)) Hlv).
Qed.

(* ================================================================= *)
(** ** Colour refinement: fair can turn unfair, and unfair fair *)

Lemma check_cr_fair : forall D k,
  check_cr D k = Fair -> wf_dataset D /\ fair_ds D (CR (ds_graph D) k).
Proof. intros D k H. pose proof (check_cr_correct D k) as C. now rewrite H in C. Qed.

(** Adding a vertex can break fairness between old vertices ... *)
Theorem cr_add_vertex_breaks : exists D x l nbrs i j,
  wf_dataset D /\ wf_dataset (add_vertex D x l nbrs) /\
  i < num_vertices (ds_graph D) /\ j < num_vertices (ds_graph D) /\
  fair_ds D (CR (ds_graph D) 1) /\
  violation_ds (add_vertex D x l nbrs) (CR (ds_graph (add_vertex D x l nbrs)) 1) i j.
Proof.
  (* The path 0 - 1 - 2, labels 0, 1, 0 (degrees 1, 2, 1). A new leaf
     at 0 gives 0 degree 2, like 1. *)
  set (D := {| ds_graph := {| dim := 0; vertex_attrs := [[]; []; []];
                              edges := [(0, 1); (1, 2)] |};
               ds_labels := [0; 1; 0] |}).
  exists D, [], 0, [0], 0, 1.
  assert (Hf : check_cr D 1 = Fair) by (vm_compute; reflexivity).
  assert (Hu : check_cr (add_vertex D [] 0 [0]) 1 = Unfair 0 1)
    by (vm_compute; reflexivity).
  pose proof (check_cr_correct (add_vertex D [] 0 [0]) 1) as C. rewrite Hu in C.
  destruct (check_cr_fair D 1 Hf) as [Hwf HF].
  refine (conj Hwf (conj (proj1 C) (conj _ (conj _ (conj HF (proj2 C)))))); cbn; lia.
Qed.

(** ... and can repair it. *)
Theorem cr_add_vertex_repairs : exists D x l nbrs i j,
  wf_dataset D /\ wf_dataset (add_vertex D x l nbrs) /\
  i < num_vertices (ds_graph D) /\ j < num_vertices (ds_graph D) /\
  violation_ds D (CR (ds_graph D) 1) i j /\
  fair_ds (add_vertex D x l nbrs) (CR (ds_graph (add_vertex D x l nbrs)) 1).
Proof.
  (* One edge 0 - 1, labels 0, 1 (both degree 1). A new leaf at 0,
     labelled 1, gives 0 degree 2. *)
  set (D := {| ds_graph := {| dim := 0; vertex_attrs := [[]; []];
                              edges := [(0, 1)] |};
               ds_labels := [0; 1] |}).
  exists D, [], 1, [0], 0, 1.
  assert (Hu : check_cr D 1 = Unfair 0 1) by (vm_compute; reflexivity).
  assert (Hf : check_cr (add_vertex D [] 1 [0]) 1 = Fair) by (vm_compute; reflexivity).
  pose proof (check_cr_correct D 1) as C. rewrite Hu in C.
  destruct (check_cr_fair _ 1 Hf) as [Hwf' HF].
  refine (conj (proj1 C) (conj Hwf' (conj _ (conj _ (conj (proj2 C) HF))))); cbn; lia.
Qed.
