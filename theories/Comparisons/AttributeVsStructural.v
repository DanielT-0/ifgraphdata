(** * AttributeVsStructural

    Attribute-based against structural notions, in two parts:
    - Attribute-based against structural notions: with only the
      attributes varied on a fixed graph, neither kind of fairness
      implies the other;
    - Adding a vertex: attribute-based distances stay the same on the
      old vertices; under a structural relation (equal degree) adding
      a vertex can turn fair into unfair and back.

    The statements use only definitions of earlier files, so this file
    has no trusted part: nothing here is trusted. *)

From Stdlib Require Import Arith List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker.
From IFGraphData.AttributeNotions Require Import Attribute.
From IFGraphData.StructuralNotions Require Import Structural.
From IFGraphData.Comparisons Require Import Closure.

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

(** [g] with the attribute vector [a v] at each vertex [v]. *)
Definition with_attrs (g : graph) (a : nat -> list nat) : graph :=
  {| dim := dim g; vertex_attrs := map a (seq 0 (num_vertices g)); edges := edges g |}.

(** [with_attrs g a] differs from [g] only in its attributes. *)
Lemma with_attrs_spec : forall g a,
  wf_graph g -> (forall v, v < num_vertices g -> length (a v) = dim g) ->
  drop_attrs (with_attrs g a) = drop_attrs g /\ wf_graph (with_attrs g a).
Proof.
  intros g a [_ Hb] Ha.
  assert (Hn : num_vertices (with_attrs g a) = num_vertices g)
    by (unfold with_attrs, num_vertices; simpl; now rewrite length_map, length_seq).
  split.
  - unfold drop_attrs, with_attrs. simpl. rewrite !map_const_repeat, length_map, length_seq.
    reflexivity.
  - split.
    + intros v Hv. simpl in Hv. apply in_map_iff in Hv as (u & <- & Hu).
      apply in_seq in Hu. apply Ha. lia.
    + intros i j Hij. rewrite Hn. now apply Hb.
Qed.

Lemma attr_with_attrs : forall g a v,
  v < num_vertices g -> attr (with_attrs g a) v = a v.
Proof.
  intros g a v Hv. unfold attr. simpl.
  rewrite (nth_indep _ [] (a 0)) by (now rewrite length_map, length_seq).
  rewrite map_nth, seq_nth by exact Hv. reflexivity.
Qed.

(* ================================================================= *)
(** ** Neither kind implies the other *)

(** Structural fairness does not imply attribute-based fairness: if
    some vector is within [ea] of some vector (possibly itself) and the
    closure of the structural relation does not join [i] and [j], some
    attributes and labels are fair under the structural relation and
    not under the attribute-based one. *)
Theorem struct_not_implies_attr : forall s f g es ea x y i j,
  wf_graph g -> length x = dim g -> length y = dim g -> f x y <= ea ->
  i < num_vertices g -> j < num_vertices g ->
  ~ eq_closure (num_vertices g) (within (struct_dist s g) es) i j ->
  exists g' l, drop_attrs g' = drop_attrs g /\ wf_graph g' /\
    fair (num_vertices g) l (within (struct_dist s g') es) /\
    ~ fair (num_vertices g) l (within (attr_dist f g') ea).
Proof.
  intros s f g es ea x y i j Hwf Hx Hy Hf Hi Hj Hnot.
  assert (Hne : j <> i) by (intros <-; exact (Hnot (ec_refl _ _ _ Hi))).
  set (a := fun v => if v =? i then x else y).
  destruct (with_attrs_spec g a Hwf) as [Hd Hg'].
  { intros v _. unfold a. now destruct (v =? i). }
  unfold struct_dist in Hnot. rewrite <- Hd in Hnot.
  assert (Hij : within (attr_dist f (with_attrs g a)) ea i j).
  { unfold within, attr_dist. rewrite !attr_with_attrs by assumption. unfold a.
    now rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq j i) Hne). }
  destruct (fair_separation _ _ _ i j (rel_dec_within _ _ _) Hi Hj Hij Hnot) as (l & Hl).
  now exists (with_attrs g a), l.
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
  exists g' l, drop_attrs g' = drop_attrs g /\ wf_graph g' /\
    fair (num_vertices g) l (within (attr_dist f g') ea) /\
    ~ fair (num_vertices g) l (within (struct_dist s g') es).
Proof.
  intros s f g es ea x y i j Hwf Hx Hy Hxy Hyx Hi Hj Hij Hs.
  set (a := fun v => if v =? i then y else x).
  assert (Hg' : drop_attrs (with_attrs g a) = drop_attrs g /\ wf_graph (with_attrs g a)).
  { apply with_attrs_spec; [exact Hwf |].
    intros v _. unfold a. now destruct (v =? i). }
  exists (with_attrs g a), (fun v => if v =? i then 1 else 0).
  split; [exact (proj1 Hg') | split; [exact (proj2 Hg') | split]].
  - intros u v Hu Hv H. unfold within, attr_dist in H.
    rewrite !attr_with_attrs in H by assumption. unfold a in H.
    destruct (u =? i), (v =? i); try reflexivity; lia.
  - unfold struct_dist. rewrite (proj1 Hg'). intros H.
    specialize (H i j Hi Hj Hs). cbv beta in H.
    rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq j i) (not_eq_sym Hij)) in H.
    discriminate.
Qed.

(* ================================================================= *)
(* ================================================================= *)
(** * Adding a vertex *)

(* ================================================================= *)
(** ** Attribute-based distances on the old vertices *)

Section AddVertex.
  Variable D : dataset.
  Variable x : list nat.
  Variable l : nat.
  Variable nbrs : list nat.

  Let g := ds_graph D.
  Let g' := ds_graph (add_vertex D x l nbrs).

  Lemma attr_add_vertex_old : forall i, i < num_vertices g -> attr g' i = attr g i.
  Proof. intros i Hi. unfold attr, g'. simpl. now apply app_nth1. Qed.

  (** The old pairs keep their attribute-based distance. *)
  Lemma attr_dist_add_vertex : forall f i j,
    i < num_vertices g -> j < num_vertices g ->
    attr_dist f g' i j = attr_dist f g i j.
  Proof.
    intros f i j Hi Hj. unfold attr_dist. now rewrite !attr_add_vertex_old.
  Qed.

End AddVertex.

(* ================================================================= *)
(** ** A structural relation: fair can turn unfair, and unfair fair

    The witness is the absolute difference of degrees at threshold 0:
    two vertices are similar iff they have the same degree. *)

Definition deg_dist (g : graph) : dist :=
  fun i j => abs_diff (degree g i) (degree g j).

(** Adding a vertex can break fairness between old vertices ... *)
Theorem struct_add_vertex_breaks : exists s es D x l nbrs i j,
  let D' := add_vertex D x l nbrs in
  wf_dataset D /\ wf_dataset D' /\
  i < num_vertices (ds_graph D) /\ j < num_vertices (ds_graph D) /\
  fair_ds D (within (struct_dist s (ds_graph D)) es) /\
  violation_ds D' (within (struct_dist s (ds_graph D')) es) i j.
Proof.
  (* The path 0 - 1 - 2, labels 0, 1, 0 (degrees 1, 2, 1). A new leaf
     at 0 gives 0 degree 2, like 1. *)
  set (D := {| ds_graph := {| dim := 0; vertex_attrs := [[]; []; []];
                              edges := [(0, 1); (1, 2)] |};
               ds_labels := [0; 1; 0] |}).
  exists deg_dist, 0, D, [], 0, [0], 0, 1. cbv zeta.
  assert (Hf : check_struct D deg_dist 0 = Fair) by (vm_compute; reflexivity).
  assert (Hu : check_struct (add_vertex D [] 0 [0]) deg_dist 0 = Unfair 0 1)
    by (vm_compute; reflexivity).
  pose proof (check_struct_correct D deg_dist 0) as C. rewrite Hf in C.
  pose proof (check_struct_correct (add_vertex D [] 0 [0]) deg_dist 0) as C'.
  rewrite Hu in C'.
  refine (conj (proj1 C) (conj (proj1 C') (conj _ (conj _ (conj (proj2 C) (proj2 C'))))));
    cbn; lia.
Qed.

(** ... and can repair it. *)
Theorem struct_add_vertex_repairs : exists s es D x l nbrs i j,
  let D' := add_vertex D x l nbrs in
  wf_dataset D /\ wf_dataset D' /\
  i < num_vertices (ds_graph D) /\ j < num_vertices (ds_graph D) /\
  violation_ds D (within (struct_dist s (ds_graph D)) es) i j /\
  fair_ds D' (within (struct_dist s (ds_graph D')) es).
Proof.
  (* One edge 0 - 1, labels 0, 1 (both degree 1). A new leaf at 0,
     labelled 1, gives 0 degree 2. *)
  set (D := {| ds_graph := {| dim := 0; vertex_attrs := [[]; []];
                              edges := [(0, 1)] |};
               ds_labels := [0; 1] |}).
  exists deg_dist, 0, D, [], 1, [0], 0, 1. cbv zeta.
  assert (Hu : check_struct D deg_dist 0 = Unfair 0 1) by (vm_compute; reflexivity).
  assert (Hf : check_struct (add_vertex D [] 1 [0]) deg_dist 0 = Fair)
    by (vm_compute; reflexivity).
  pose proof (check_struct_correct D deg_dist 0) as C. rewrite Hu in C.
  pose proof (check_struct_correct (add_vertex D [] 1 [0]) deg_dist 0) as C'.
  rewrite Hf in C'.
  refine (conj (proj1 C) (conj (proj1 C') (conj _ (conj _ (conj (proj2 C) (proj2 C'))))));
    cbn; lia.
Qed.
