(** * CRColouring

    Colour refinement (1-WL) computed as a colouring (thesis Ch. 5). It
    formalises the computation of Grohe et al.: each round pairs a
    vertex's colour with the multiset of its neighbours' colours and
    relabels the pairs by integers. Here colours are natural numbers
    throughout instead of nested multisets, and the multiset is a count
    vector instead of a sorted list.

    One round gives every vertex a signature, its own colour followed
    by one neighbour count per vertex of the graph, and then replaces
    every distinct signature by a number ([relabel]). The test
    [crfrom_colb] compares the colours after [k] rounds.

    Headline theorem: [cr_colouring_agrees], the two formalisations
    agree on the vertices: the colour test [crfrom_colb] equals the
    relation [crfrom_relb] of [CRRelation]. [crfrom_decides] and
    [CR_decides] follow from it.

    Colour refinement reaches the checker as a distance: [d_cr g k] is 0 if the
    colours after [k] rounds agree and 1 otherwise; the colouring is
    computed once per graph. The matching theorem [d_cr_iff_CR]
    says that [within (d_cr g k) 0] is [CR g k] on the vertices.
    The notion's check [check_cr D k] fixes [eps = 0]; its guarantees
    hold for the colouring's relation ([check_dist]) and, through
    [d_cr_iff_CR], for [CR]. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker Lists.
From IFGraphData.StructuralNotions Require Import CRRelation.

(* ================================================================= *)
(** ** The colouring *)

(** A colouring stores the colour of vertex [v] at position [v]. *)
Definition colouring := list nat.

Definition col_at (c : colouring) (v : nat) : nat := nth v c 0.

(** Replace every signature by its index among the distinct ones. *)
Definition relabel (sigs : list (list nat)) : colouring :=
  let table := dedup sigs in
  map (fun s => index_of s table) sigs.

(** Signature of [v]: its colour, then for every vertex [x] in order
    the number of neighbours of [v] that have the colour of [x]. *)
Definition signature (g : graph) (c : colouring) (v : nat) : list nat :=
  col_at c v ::
  map (fun x => count (fun u => col_at c u =? col_at c x) (neighbours g v))
      (seq 0 (num_vertices g)).

Fixpoint cr_colouring (g : graph) (c0 : nat -> list nat) (k : nat)
  : colouring :=
  match k with
  | 0 => relabel (map c0 (seq 0 (num_vertices g)))
  | S k' =>
      let c := cr_colouring g c0 k' in
      relabel (map (signature g c) (seq 0 (num_vertices g)))
  end.

(** The test: equal colours after [k] rounds. *)
Definition crfrom_colb (g : graph) (c0 : nat -> list nat) (k : nat) : brel :=
  let c := cr_colouring g c0 k in fun i j => col_at c i =? col_at c j.

Definition cr_colb (g : graph) (k : nat) : brel := crfrom_colb g (fun _ => []) k.

(* ================================================================= *)
(** ** Relabelling: equal numbers iff equal signatures *)

Lemma col_at_relabel : forall sigs a, a < length sigs ->
  col_at (relabel sigs) a = index_of (nth a sigs []) (dedup sigs).
Proof.
  intros sigs a Ha. unfold col_at, relabel.
  rewrite (nth_indep _ 0 (index_of [] (dedup sigs)))
    by (now rewrite length_map).
  apply (map_nth (fun s => index_of s (dedup sigs))).
Qed.

Lemma relabel_eq : forall sigs a b,
  a < length sigs -> b < length sigs ->
  (col_at (relabel sigs) a =? col_at (relabel sigs) b)
  = list_eqb (nth a sigs []) (nth b sigs []).
Proof.
  intros sigs a b Ha Hb. apply eq_true_iff_eq.
  rewrite Nat.eqb_eq, list_eqb_true_iff.
  rewrite (col_at_relabel sigs a Ha), (col_at_relabel sigs b Hb).
  split.
  - apply index_of_inj; apply in_dedup; now apply nth_In.
  - now intros ->.
Qed.

(** The same for a list of signatures tabulated over the vertices. *)
Lemma relabel_tab_eq : forall n (F : nat -> list nat) v w,
  v < n -> w < n ->
  (col_at (relabel (map F (seq 0 n))) v =? col_at (relabel (map F (seq 0 n))) w)
  = list_eqb (F v) (F w).
Proof.
  intros n F v w Hv Hw.
  rewrite relabel_eq by (now rewrite length_map, length_seq).
  now rewrite !nth_map_seq.
Qed.

(* ================================================================= *)
(** ** One refinement round *)

(** Equal signatures are the step clause: same colour and, for every
    vertex [x], equally many neighbours with the colour of [x]. *)
Lemma list_eqb_signature : forall g c v w,
  list_eqb (signature g c v) (signature g c w) =
  (col_at c v =? col_at c w) &&
  forallb (fun x =>
    count (fun u => col_at c u =? col_at c x) (neighbours g v) =?
    count (fun u => col_at c u =? col_at c x) (neighbours g w))
    (seq 0 (num_vertices g)).
Proof.
  intros g c v w. unfold signature. cbn [list_eqb].
  now rewrite list_eqb_map.
Qed.

(** If [c] agrees with a boolean relation [S0] on the vertices, then
    one round on [c] agrees with the step clause for [S0]. *)
Lemma step_correct : forall g (c : colouring) (S0 : nat -> nat -> bool) v w,
  (forall a b, a < num_vertices g -> b < num_vertices g ->
     (col_at c a =? col_at c b) = S0 a b) ->
  v < num_vertices g -> w < num_vertices g ->
  (col_at (relabel (map (signature g c) (seq 0 (num_vertices g)))) v =?
   col_at (relabel (map (signature g c) (seq 0 (num_vertices g)))) w)
  = S0 v w &&
    forallb (fun x =>
      count (fun u => S0 u x) (neighbours g v) =?
      count (fun u => S0 u x) (neighbours g w))
      (seq 0 (num_vertices g)).
Proof.
  intros g c S0 v w Hc Hv Hw.
  rewrite (relabel_tab_eq _ _ v w Hv Hw), list_eqb_signature.
  rewrite (Hc v w Hv Hw). f_equal.
  apply forallb_ext_in. intros x Hx. apply in_seq in Hx.
  assert (E : forall i,
    count (fun u => col_at c u =? col_at c x) (neighbours g i)
    = count (fun u => S0 u x) (neighbours g i)).
  { intros i. apply count_ext. intros u Hu.
    apply in_neighbours_iff in Hu. apply Hc; [tauto | lia]. }
  now rewrite !E.
Qed.

(* ================================================================= *)
(** ** The two formalisations agree *)

(** The colouring and the relation agree on the vertices. *)
Theorem cr_colouring_agrees : forall g c0 k v w,
  v < num_vertices g -> w < num_vertices g ->
  crfrom_colb g c0 k v w = crfrom_relb g c0 k v w.
Proof.
  intros g c0 k. unfold crfrom_colb.
  induction k as [| k IH]; intros v w Hv Hw; cbn [cr_colouring crfrom_relb].
  - now apply relabel_tab_eq.
  - now apply step_correct.
Qed.

(** The colour test decides the relation. *)
Theorem crfrom_decides : forall g c0 k,
  decides (num_vertices g) (fun i j => crfrom_relb g c0 k i j = true) (crfrom_colb g c0 k).
Proof.
  intros g c0 k. split; intros i j Hi Hj H.
  - now rewrite <- cr_colouring_agrees.
  - now rewrite cr_colouring_agrees.
Qed.

Theorem CR_decides : forall g k,
  decides (num_vertices g) (CR g k) (cr_colb g k).
Proof. intros g k. apply crfrom_decides. Qed.

(* ================================================================= *)
(** ** Colour refinement as a distance, and the check for CR *)

(** Inputs: [g]: graph; [k]: number of rounds.
    0 if the colours after [k] rounds agree, else 1. The colouring is
    computed once per graph, outside the per-pair function. *)
Definition d_cr (g : graph) (k : nat) : dist :=
  let c := cr_colouring g (fun _ => []) k in
  fun i j => if col_at c i =? col_at c j then 0 else 1.

(** The matching theorem: the distance at threshold 0 is the
    relation [CR] on the vertices. *)
Theorem d_cr_iff_CR : forall g k i j,
  i < num_vertices g -> j < num_vertices g ->
  (within (d_cr g k) 0 i j <-> CR g k i j).
Proof.
  intros g k i j Hi Hj. destruct (CR_decides g k) as [Hs Hc].
  unfold within.
  change (d_cr g k i j) with (if cr_colb g k i j then 0 else 1).
  split; intros H.
  - apply (Hs i j Hi Hj). destruct (cr_colb g k i j); [reflexivity | lia].
  - rewrite (Hc i j Hi Hj H). lia.
Qed.

(** Inputs: [D]: dataset; [k]: number of rounds. *)
Definition check_cr (D : dataset) (k : nat) : verdict :=
  check_dist D (d_cr (ds_graph D) k) 0.

(** Both inclusions between [within (d_cr g k) 0] and [CR g k]
    on the vertices. *)
Lemma d_cr_sub_CR : forall g k,
  sub_on (num_vertices g) (within (d_cr g k) 0) (CR g k).
Proof. intros g k i j Hi Hj. now apply d_cr_iff_CR. Qed.

Lemma CR_sub_d_cr : forall g k,
  sub_on (num_vertices g) (CR g k) (within (d_cr g k) 0).
Proof. intros g k i j Hi Hj. now apply d_cr_iff_CR. Qed.

(** One guarantee per verdict, stated over [CR]. *)
Theorem check_cr_correct : forall D k,
  match check_cr D k with
  | Fair       => wf_dataset D /\ fair_ds D (CR (ds_graph D) k)
  | Unfair i j => wf_dataset D /\
                  violation_ds D (CR (ds_graph D) k) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof.
  intros D k. unfold check_cr.
  pose proof (check_dist_correct D (d_cr (ds_graph D) k) 0) as H.
  destruct (check_dist D (d_cr (ds_graph D) k) 0).
  - exact H.
  - destruct H as [Hwf Hv]. split; [exact Hwf |].
    exact (violation_sub_on _ _ _ _ _ _ (d_cr_sub_CR _ k) Hv).
  - destruct H as [Hwf Hf]. split; [exact Hwf |].
    exact (fair_antitone _ _ _ _ (CR_sub_d_cr _ k) Hf).
Qed.

(** Completeness on well-formed input, stated over [CR]. *)
Theorem check_cr_complete : forall D k,
  wf_dataset D -> fair_ds D (CR (ds_graph D) k) ->
  check_cr D k = Fair.
Proof.
  intros D k Hwf Hfair. unfold check_cr.
  apply (check_dist_complete _ _ _ Hwf).
  exact (fair_antitone _ _ _ _ (d_cr_sub_CR _ k) Hfair).
Qed.
