(** * Comparisons

    The results of thesis Ch. 6: when fairness under one similarity
    relation implies fairness under another. The sections of Part B
    mirror the four sections of the chapter:
    - 6.1 Comparing through relations: fairness and the equivalence
      closure, and which implications between fairness notions hold
      for every labelling;
    - 6.2 Within a kind: attribute-based notions along their
      parameters (threshold, sensitive positions), and the chain of
      structural relations from equality to colour refinement;
    - 6.3 Across kinds: attribute-based against structural notions
      when only the attributes vary, and structural notions on edges
      that come from the attributes;
    - 6.4 Changing the data: adding a vertex.

    Part A holds the trusted definitions that the statements of this
    chapter use and that no earlier file defines. Part B is proved.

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
(** ** Attribute positions and comparison functions *)

(** Inputs: [I], [J]: lists of attribute positions. [subseq I J]: [I]
    is [J] with some entries deleted, the order kept. (The Stdlib has
    no subsequence relation on lists.) Constructors: [subseq_nil]: the
    empty list; [subseq_skip]: an entry of [J] deleted;
    [subseq_keep]: an entry of [J] kept. *)
Inductive subseq : list nat -> list nat -> Prop :=
| subseq_nil  : subseq [] []
| subseq_skip : forall a I J, subseq I J -> subseq I (a :: J)
| subseq_keep : forall a I J, subseq I J -> subseq (a :: I) (a :: J).

(** Inputs: [f]: comparison function. [f] does not grow when positions
    are dropped: compared on a subsequence [I] of the positions [J], two
    vectors are at most as far apart as on [J]. Used as a
    hypothesis only. *)
Definition drop_mono (f : attr_cmp) : Prop :=
  forall I J x y, subseq I J -> apply_on f I x y <= apply_on f J x y.

(** Inputs: [f]: comparison function; [dim]: vector length; [eps]:
    threshold. Some vector of length [dim] is within [eps] of itself
    under [f]. Used as a hypothesis only. *)
Definition cmp_self_within (f : attr_cmp) (dim eps : nat) : Prop :=
  exists x, length x = dim /\ f x x <= eps.

(** Inputs: [f]: comparison function; [dim]: vector length; [eps]:
    threshold; [n]: number of vectors. There are [n] vectors of length
    [dim] that are pairwise more than [eps] apart under [f]. Used as a
    hypothesis only. *)
Definition cmp_far_vectors (f : attr_cmp) (dim eps n : nat) : Prop :=
  exists xs, length xs = n /\ Forall (fun x => length x = dim) xs /\
    forall i j, i < n -> j < n -> i <> j -> eps < f (nth i xs []) (nth j xs []).

(* ================================================================= *)
(** ** Graphs that differ in their attributes, and edges from the
    attributes *)

(** Inputs: [g], [g']: graphs. Only the attributes differ: [g'] has the
    same edges, vertices and dimension as [g], and is well-formed. *)
Definition only_attrs_differ (g g' : graph) : Prop :=
  edges g' = edges g /\ num_vertices g' = num_vertices g /\ dim g' = dim g /\
  wf_graph g'.

(** Inputs: [g]: graph. The edges come from the attributes: whether two
    distinct vertices are adjacent depends only on their two attribute
    vectors, and so does whether a vertex has a self-loop. Any rule
    qualifies, also one that depends on the whole dataset. *)
Definition attrs_determine_edges (g : graph) : Prop :=
  let n := num_vertices g in
  (forall u v u' v', u < n -> v < n -> u' < n -> v' < n -> u <> v -> u' <> v' ->
     attr g u = attr g u' -> attr g v = attr g v' -> adj g u v = adj g u' v') /\
  (forall u u', u < n -> u' < n -> attr g u = attr g u' -> adj g u u = adj g u' u').

(** Inputs: [s]: structural notion (a graph to a distance). [s]
    respects automorphisms: moving both vertices by an automorphism of
    the graph leaves their distance unchanged. Used as a hypothesis
    only. *)
Definition respects_aut (s : graph -> dist) : Prop :=
  forall g phi, is_automorphism g phi ->
    forall i j, i < num_vertices g -> j < num_vertices g ->
      s g (phi i) (phi j) = s g i j.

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
From IFGraphData.AttributeNotions Require Import FTU.
From IFGraphData.StructuralNotions Require Import CRLists CRSpec CRAlgorithm CRAlgorithmProof.

(* ================================================================= *)
(* ================================================================= *)
(** * 6.1 Comparing through relations *)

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

(** 1.4: fairness for [R] is fairness for its equivalence closure. *)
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

Lemma rel_dec_eq_closure : forall n R, rel_dec n R -> rel_dec n (eq_closure n R).
Proof.
  intros n R [Rb HRb]. exists (fun i j => closure_class n Rb i =? closure_class n Rb j).
  intros i j Hi Hj. rewrite Nat.eqb_eq. now apply closure_class_spec.
Qed.

(* ================================================================= *)
(** ** Implications between fairness notions *)

(** 1.5: fairness for [R] implies fairness for [R'], for every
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

(** 1.5b: a pair outside the closure separates the two notions. *)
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
(** ** Verdicts *)

(** 1.6: an implication between fairness notions carries over to the
    verdicts of their checks. *)
Lemma verdict_transfer : forall (c1 c2 : dataset -> verdict) (R R' : dataset -> rel) D,
  (c1 D = Fair -> wf_dataset D /\ fair_ds D (R D)) ->
  (wf_dataset D -> fair_ds D (R' D) -> c2 D = Fair) ->
  (fair_ds D (R D) -> fair_ds D (R' D)) ->
  c1 D = Fair -> c2 D = Fair.
Proof.
  intros c1 c2 R R' D H1 H2 H3 Hc. destruct (H1 Hc) as [Hwf Hf]. auto.
Qed.

(* ================================================================= *)
(** ** Labellings as datasets *)

(** A labelling turned into a dataset on [g] (one label per vertex). *)
Definition dataset_of (g : graph) (l : nat -> nat) : dataset :=
  {| ds_graph := g; ds_labels := map l (seq 0 (num_vertices g)) |}.

Lemma label_dataset_of : forall g l i,
  i < num_vertices g -> label (dataset_of g l) i = l i.
Proof. intros g l i Hi. unfold label. simpl. now apply nth_map_seq. Qed.

Lemma wf_dataset_of : forall g l, wf_graph g -> wf_dataset (dataset_of g l).
Proof.
  intros g l Hwf. split; [exact Hwf |]. simpl. now rewrite length_map, length_seq.
Qed.

Lemma fair_ds_dataset_of : forall g l R,
  fair_ds (dataset_of g l) R <-> fair (num_vertices g) l R.
Proof.
  intros g l R. unfold fair_ds, fair. simpl.
  split; intros H i j Hi Hj HR; specialize (H i j Hi Hj HR);
    rewrite !label_dataset_of in *; assumption.
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * 6.2 Within a kind: attribute-based notions *)

(* ================================================================= *)
(** ** The threshold *)

(** 2.1: a labelling is fair for [within d eps] iff every pair with
    different labels is more than [eps] apart; so the largest fair
    threshold lies just below the least such distance. *)
Theorem fair_within_iff : forall n l d eps,
  fair n l (within d eps) <->
  forall i j, i < n -> j < n -> l i <> l j -> eps < d i j.
Proof.
  intros n l d eps. unfold within. split.
  - intros H i j Hi Hj Hne. destruct (le_lt_dec (d i j) eps) as [Hle | Hlt]; [| exact Hlt].
    exfalso. exact (Hne (H i j Hi Hj Hle)).
  - intros H i j Hi Hj Hle. destruct (Nat.eq_dec (l i) (l j)) as [E | Hne]; [exact E |].
    pose proof (H i j Hi Hj Hne). lia.
Qed.

(** 2.2: fair at a threshold, fair at every smaller one. *)
Corollary fair_within_mono : forall n l d eps eps',
  eps <= eps' -> fair n l (within d eps') -> fair n l (within d eps).
Proof. intros n l d eps eps' Hle. apply fair_antitone, within_mono, Hle. Qed.

(* ================================================================= *)
(** ** Fewer compared positions *)

Lemma subseq_filter : forall (p q : nat -> bool) l,
  (forall x, p x = true -> q x = true) -> subseq (filter p l) (filter q l).
Proof.
  intros p q l H. induction l as [| a l IH]; simpl; [constructor |].
  destruct (p a) eqn:Ep.
  - rewrite (H a Ep). now constructor.
  - destruct (q a); [now constructor | exact IH].
Qed.

Lemma existsb_eqb_iff : forall k sens, existsb (Nat.eqb k) sens = true <-> In k sens.
Proof.
  intros k sens. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply Nat.eqb_eq in E. now subst.
  - intros H. exists k. split; [exact H | apply Nat.eqb_refl].
Qed.

(** More sensitive positions, fewer compared positions. *)
Lemma unaware_subseq : forall dim sens sens',
  incl sens sens' -> subseq (unaware dim sens') (unaware dim sens).
Proof.
  intros dim sens sens' Hincl. apply subseq_filter. intros k H.
  apply negb_true_iff in H. apply negb_true_iff.
  apply not_true_iff_false. intros Hk. apply existsb_eqb_iff, Hincl in Hk.
  apply existsb_eqb_iff in Hk. congruence.
Qed.

(** The three toolbox functions do not grow when positions are dropped. *)
Lemma drop_mono_sum_abs_diff : drop_mono sum_abs_diff.
Proof. intros I J x y H. unfold apply_on, project. induction H; simpl; lia. Qed.

Lemma drop_mono_max_abs_diff : drop_mono max_abs_diff.
Proof. intros I J x y H. unfold apply_on, project. induction H; simpl; lia. Qed.

Lemma drop_mono_count_diff : drop_mono count_diff.
Proof. intros I J x y H. unfold apply_on, project. induction H; simpl; lia. Qed.

(** 2.3: with more sensitive positions, more pairs are FTU-similar. *)
Theorem ftu_sub_more_sens : forall f sens sens' g n eps,
  drop_mono f -> incl sens sens' ->
  sub_on n (within (ftu_dist f sens g) eps) (within (ftu_dist f sens' g) eps).
Proof.
  intros f sens sens' g n eps Hf Hincl i j _ _ H. unfold within, ftu_dist, attr_dist in *.
  pose proof (Hf _ _ (attr g i) (attr g j) (unaware_subseq (dim g) _ _ Hincl)). lia.
Qed.

Corollary ftu_fair_more_sens : forall f sens sens' g n l eps,
  drop_mono f -> incl sens sens' ->
  fair n l (within (ftu_dist f sens' g) eps) -> fair n l (within (ftu_dist f sens g) eps).
Proof.
  intros f sens sens' g n l eps Hf Hincl. apply fair_antitone.
  now apply ftu_sub_more_sens.
Qed.

Lemma check_ftu_fair : forall D f sens eps,
  check_ftu D f sens eps = Fair ->
  wf_dataset D /\ sens_valid (ds_graph D) sens /\
  fair_ds D (within (ftu_dist f sens (ds_graph D)) eps).
Proof.
  intros D f sens eps H. pose proof (check_ftu_correct D f sens eps) as C.
  now rewrite H in C.
Qed.

Corollary check_ftu_more_sens : forall D f sens sens' eps,
  drop_mono f -> incl sens sens' ->
  check_ftu D f sens' eps = Fair -> check_ftu D f sens eps = Fair.
Proof.
  intros D f sens sens' eps Hf Hincl H.
  destruct (check_ftu_fair D f sens' eps H) as (_ & Hs' & _).
  assert (Hs : sens_valid (ds_graph D) sens) by (intros p Hp; apply Hs', Hincl, Hp).
  revert H. apply (verdict_transfer (fun D => check_ftu D f sens' eps)
                     (fun D => check_ftu D f sens eps)
                     (fun D => within (ftu_dist f sens' (ds_graph D)) eps)
                     (fun D => within (ftu_dist f sens (ds_graph D)) eps)).
  - intros H. destruct (check_ftu_fair D f sens' eps H) as (Hwf & _ & Hfair). tauto.
  - intros Hwf Hfair. now apply check_ftu_complete.
  - now apply ftu_fair_more_sens.
Qed.

(* ================================================================= *)
(** ** The two ends: every position sensitive, none sensitive *)

(** 2.4: with every position sensitive, all pairs are FTU-similar (if
    [f] puts two empty vectors within [eps]). *)
Theorem ftu_all_sens_total : forall f sens g eps,
  (forall p, p < dim g -> In p sens) -> f [] [] <= eps ->
  forall i j, within (ftu_dist f sens g) eps i j.
Proof.
  intros f sens g eps Hall Hf i j. unfold within, ftu_dist, attr_dist, apply_on.
  replace (unaware (dim g) sens) with (@nil nat); [exact Hf |].
  symmetry. apply filter_none. intros p Hp. apply in_seq in Hp.
  apply negb_false_iff, existsb_eqb_iff, Hall. lia.
Qed.

Corollary ftu_all_sens_fair_iff : forall f sens g n l eps,
  (forall p, p < dim g -> In p sens) -> f [] [] <= eps ->
  (fair n l (within (ftu_dist f sens g) eps) <->
   forall i j, i < n -> j < n -> l i = l j).
Proof.
  intros f sens g n l eps Hall Hf. split.
  - intros H i j Hi Hj. apply H; auto. now apply ftu_all_sens_total.
  - intros H i j Hi Hj _. auto.
Qed.

Lemma project_seq : forall x, project (seq 0 (length x)) x = x.
Proof.
  intros x. unfold project. apply (nth_ext _ _ 0 0).
  - now rewrite length_map, length_seq.
  - intros k Hk. rewrite length_map, length_seq in Hk. now rewrite nth_map_seq.
Qed.

(** With no sensitive position, FTU compares the full vectors. *)
Lemma ftu_no_sens_full : forall f g i j,
  wf_graph g -> i < num_vertices g -> j < num_vertices g ->
  ftu_dist f [] g i j = attr_dist f g i j.
Proof.
  intros f g i j Hwf Hi Hj. unfold ftu_dist, attr_dist, apply_on.
  replace (unaware (dim g) []) with (seq 0 (dim g)) by (symmetry; now apply filter_all).
  rewrite <- (attr_length g i Hwf Hi) at 1. rewrite <- (attr_length g j Hwf Hj).
  now rewrite !project_seq.
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * 6.2 Within a kind: structural notions *)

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

(** 2.5: equality, same neighbours, automorphisms, the stable colouring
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

Corollary CR_fair_Aut_fair : forall D k,
  fair_ds D (CR (ds_graph D) k) -> fair_ds D (Aut (ds_graph D)).
Proof. intros D k. apply fair_antitone. apply Aut_sub_CR. Qed.

Corollary CR_inf_fair_Aut_fair : forall D,
  fair_ds D (CR_inf (ds_graph D)) -> fair_ds D (Aut (ds_graph D)).
Proof. intros D. apply fair_antitone. apply Aut_sub_CR_inf. Qed.

(* ================================================================= *)
(** ** Every round can split a pair: paths

    The path [0 - 1 - ... - (m-1)]. After [r] rounds a vertex's colour
    tells its distance to the nearer end, capped at [r]. *)

Definition path_graph (m : nat) : graph :=
  {| dim := 0; vertex_attrs := repeat [] m;
     edges := map (fun v => (v, S v)) (seq 0 (m - 1)) |}.

Lemma num_vertices_path : forall m, num_vertices (path_graph m) = m.
Proof. intros m. unfold num_vertices. simpl. apply repeat_length. Qed.

Lemma wf_path : forall m, wf_graph (path_graph m).
Proof.
  intros m. split.
  - intros v Hv. simpl in Hv. apply repeat_spec in Hv. now subst.
  - intros i j Hin. rewrite num_vertices_path. simpl in Hin.
    apply in_map_iff in Hin as (v & E & Hv). injection E as <- <-.
    apply in_seq in Hv. lia.
Qed.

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

(** 2.7: every round of colour refinement splits some pair. *)
Theorem CR_rounds_strict : forall k, exists g i j,
  i < num_vertices g /\ j < num_vertices g /\ CR g k i j /\ ~ CR g (S k) i j.
Proof.
  intros k. exists (path_graph (2 * k + 4)), k, (S k).
  rewrite num_vertices_path. repeat split; try lia.
  - apply path_CR_inner; lia.
  - intros H. apply path_CR_depth in H; lia.
Qed.

Corollary CR_rounds_strict_fair : forall k, exists D,
  wf_dataset D /\ fair_ds D (CR (ds_graph D) (S k)) /\
  ~ fair_ds D (CR (ds_graph D) k).
Proof.
  intros k. set (g := path_graph (2 * k + 4)).
  assert (Hn : num_vertices g = 2 * k + 4) by apply num_vertices_path.
  destruct (fair_separation (num_vertices g) (CR g (S k)) (CR g k) k (S k))
    as (l & Hf & Hnf).
  - apply rel_dec_CR.
  - lia.
  - lia.
  - apply path_CR_inner; lia.
  - rewrite eq_closure_equiv by (apply CR_equiv || lia).
    intros H. apply path_CR_depth in H; lia.
  - exists (dataset_of g l). split; [apply wf_dataset_of, wf_path |].
    simpl. rewrite !fair_ds_dataset_of. tauto.
Qed.

(* ================================================================= *)
(** ** Rounds and the stable colouring *)

(** 2.8: from round [n] on, [CR] is the stable colouring. *)
Theorem CR_stable_eq : forall g k i j,
  num_vertices g <= k -> i < num_vertices g -> j < num_vertices g ->
  (CR g k i j <-> CR_inf g i j).
Proof.
  intros g k i j Hk Hi Hj. unfold CR_inf. rewrite same_colour_inf_iff_n by assumption.
  unfold CR. symmetry. exact (stable_at_le g _ _ k (stable_at_n g _) Hk i j Hi Hj).
Qed.

Corollary fair_CR_some_round_iff : forall D,
  (exists k, fair_ds D (CR (ds_graph D) k)) <-> fair_ds D (CR_inf (ds_graph D)).
Proof.
  intros D. split.
  - intros [k Hf]. exact (fair_antitone _ _ _ _ (CR_inf_sub_CR _ k) Hf).
  - intros Hf. exists (num_vertices (ds_graph D)).
    apply (fair_antitone _ _ _ _ (fun i j Hi Hj => proj1 (CR_stable_eq _ _ i j (le_n _) Hi Hj))).
    exact Hf.
Qed.

Lemma check_cr_fair : forall D k,
  check_cr D k = Fair -> wf_dataset D /\ fair_ds D (CR (ds_graph D) k).
Proof. intros D k H. pose proof (check_cr_correct D k) as C. now rewrite H in C. Qed.

Lemma check_cr_inf_fair : forall D,
  check_cr_inf D = Fair -> wf_dataset D /\ fair_ds D (CR_inf (ds_graph D)).
Proof. intros D H. pose proof (check_cr_inf_correct D) as C. now rewrite H in C. Qed.

Corollary check_cr_mono : forall D k k',
  k <= k' -> check_cr D k = Fair -> check_cr D k' = Fair.
Proof.
  intros D k k' Hle.
  apply (verdict_transfer (fun D => check_cr D k) (fun D => check_cr D k')
           (fun D => CR (ds_graph D) k) (fun D => CR (ds_graph D) k')).
  - apply check_cr_fair.
  - apply check_cr_complete.
  - apply fair_antitone, CR_refines_le, Hle.
Qed.

Corollary check_cr_check_cr_inf : forall D k,
  check_cr D k = Fair -> check_cr_inf D = Fair.
Proof.
  intros D k.
  apply (verdict_transfer (fun D => check_cr D k) check_cr_inf
           (fun D => CR (ds_graph D) k) (fun D => CR_inf (ds_graph D))).
  - apply check_cr_fair.
  - apply check_cr_inf_complete.
  - apply fair_antitone, CR_inf_sub_CR.
Qed.

(* ================================================================= *)
(** ** What the CR checks prove about [Aut] *)

(** 2.9: a [Fair] verdict of a CR check proves [Aut]-fairness. *)
Corollary check_cr_proves_Aut_fair : forall D k,
  check_cr D k = Fair -> wf_dataset D /\ fair_ds D (Aut (ds_graph D)).
Proof.
  intros D k H. destruct (check_cr_fair D k H) as [Hwf Hf].
  split; [exact Hwf | exact (CR_fair_Aut_fair D k Hf)].
Qed.

Corollary check_cr_inf_proves_Aut_fair : forall D,
  check_cr_inf D = Fair -> wf_dataset D /\ fair_ds D (Aut (ds_graph D)).
Proof.
  intros D H. destruct (check_cr_inf_fair D H) as [Hwf Hf].
  split; [exact Hwf | exact (CR_inf_fair_Aut_fair D Hf)].
Qed.

(* ================================================================= *)
(** ** The two ends of the chain *)

(** 2.10: round 0 relates all pairs, so it forces one label. *)
Lemma fair_CR_0_iff : forall D,
  fair_ds D (CR (ds_graph D) 0) <->
  forall i j, i < num_vertices (ds_graph D) -> j < num_vertices (ds_graph D) ->
    label D i = label D j.
Proof.
  intros D. split; intros H i j Hi Hj; [apply H; auto; apply CR_0 | intros _; auto].
Qed.

Lemma fair_eq_always : forall n l, fair n l (@eq nat).
Proof. intros n l i j _ _ ->. reflexivity. Qed.
