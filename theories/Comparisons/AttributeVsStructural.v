(** * AttributeVsStructural

    Attribute-based against structural notions. Part B has two parts:
    - Attribute-based against structural notions: with only the
      attributes varied on a fixed graph, neither kind of fairness
      implies the other;
    - Adding a vertex: under a relation that stays the same on the old
      vertices fairness after implies fairness before and violations
      persist, as for attribute-based relations; under colour refinement
      adding a vertex can turn fair into unfair and back.

    Part A holds the trusted definitions that the statements of this
    file use and that no earlier file defines:
    - graphs that differ in their attributes: [only_attrs_differ];
    - adding a vertex: [add_vertex].
    Part B is proved. *)

From Stdlib Require Import Arith List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness.
From IFGraphData.AttributeNotions Require Import Attribute.
From IFGraphData.StructuralNotions Require Import Structural.
From IFGraphData.Comparisons Require Import Closure.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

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
From IFGraphData.Core Require Import Checker.
From IFGraphData.StructuralNotions Require Import CRLists CRSpec CRAlgorithm CRAlgorithmProof.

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

End AddVertex.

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
