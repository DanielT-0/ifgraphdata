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
