(** * Examples

    A small running example, one ill-formed graph per
    well-formedness condition, and the checker run on the running
    example with the attribute distance over all attributes (thesis
    Ch. 4 and Ch. 5), with Fairness Through Unawareness (FTU), with a
    distance given as a table (thesis Ch. 4; plus two tables of the
    wrong shape) and with the structural notions CR^(k) and CR^(∞)
    (thesis Ch. 5), and a union of two equivalences that is not
    transitive (thesis Ch. 6).
    At the end,
    separate from the running example: a triangle next to a 4-cycle
    that is [Aut]-fair although the CR checks answer [Unfair], and
    small graphs that show each step of the structural chain strict
    (thesis Ch. 6).

    This file comes last in the build. No file in [theories/] other
    than later example files may import it. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker CheckerProof.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import Structural CRSpec CRAlgorithm CRAlgorithmProof Automorphism.
From IFGraphData Require Import Comparisons.

(* ================================================================= *)
(** ** Running example

    Six vertices with three attributes each; position 0 is the
    sensitive attribute. A triangle 0-1-2, joined to the path
    2-3-4-5.

<<
        0
       / \
      1---2---3---4---5
>>
*)

Definition ex_graph : graph := {|
  dim   := 3;
  vertex_attrs :=
    [[0; 1; 0]; [1; 1; 0]; [1; 0; 1]; [1; 2; 1]; [0; 1; 0]; [0; 3; 1]];
  edges := [(0, 1); (1, 2); (0, 2); (2, 3); (3, 4); (4, 5)]
|}.

Definition ex_dataset : dataset := {|
  ds_graph  := ex_graph;
  ds_labels := [0; 1; 0; 1; 1; 0]
|}.

Example ex_graph_wfb : wf_graphb ex_graph = true.
Proof. reflexivity. Qed.

Example ex_graph_wf : wf_graph ex_graph.
Proof. apply wf_graphb_iff. reflexivity. Qed.

Example ex_dataset_wf : wf_dataset ex_dataset.
Proof. apply wf_datasetb_iff. reflexivity. Qed.

Example ex_num_vertices : num_vertices ex_graph = 6.
Proof. reflexivity. Qed.

Example ex_attr_3 : attr ex_graph 3 = [1; 2; 1].
Proof. reflexivity. Qed.

(** Edge (1, 2) is listed as [(1, 2)] but is found in both directions. *)
Example ex_adj_1_2 : adj ex_graph 1 2 = true.
Proof. reflexivity. Qed.

Example ex_adj_2_1 : adj ex_graph 2 1 = true.
Proof. reflexivity. Qed.

Example ex_adj_0_3 : adj ex_graph 0 3 = false.
Proof. reflexivity. Qed.

Example ex_neighbours_2 : neighbours ex_graph 2 = [0; 1; 3].
Proof. reflexivity. Qed.

Example ex_neighbours_5 : neighbours ex_graph 5 = [4].
Proof. reflexivity. Qed.

Example ex_degree_2 : degree ex_graph 2 = 3.
Proof. reflexivity. Qed.

Example ex_degree_5 : degree ex_graph 5 = 1.
Proof. reflexivity. Qed.

Example ex_label_3 : label ex_dataset 3 = 1.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** Duplicate edges are harmless

    The running example with edge 1-2 stored twice: as [(1, 2)] and
    as [(2, 1)]. Adjacency, neighbours and degree are unchanged. *)

Definition dup_graph : graph := {|
  dim   := 3;
  vertex_attrs := vertex_attrs ex_graph;
  edges := edges ex_graph ++ [(2, 1)]
|}.

Example dup_graph_wf : wf_graphb dup_graph = true.
Proof. reflexivity. Qed.

(** All 6 x 6 vertex pairs. *)
Definition all_pairs : list (nat * nat) :=
  list_prod (seq 0 6) (seq 0 6).

Example dup_adj_same :
  map (fun '(i, j) => adj dup_graph i j) all_pairs
  = map (fun '(i, j) => adj ex_graph i j) all_pairs.
Proof. reflexivity. Qed.

Example dup_neighbours_same :
  map (neighbours dup_graph) (seq 0 6) = map (neighbours ex_graph) (seq 0 6).
Proof. reflexivity. Qed.

Example dup_degree_same :
  map (degree dup_graph) (seq 0 6) = map (degree ex_graph) (seq 0 6).
Proof. reflexivity. Qed.

(** In particular, vertex 1 still has degree 2, not 3. *)
Example dup_degree_1 : degree dup_graph 1 = 2.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** Self-loops are allowed

    The running example with a loop at vertex 2. The graph is still
    well-formed, and 2 counts as its own neighbour. *)

Definition loop_graph : graph := {|
  dim   := 3;
  vertex_attrs := vertex_attrs ex_graph;
  edges := edges ex_graph ++ [(2, 2)]
|}.

Example loop_graph_wf : wf_graphb loop_graph = true.
Proof. reflexivity. Qed.

Example loop_graph_neighbour : In 2 (neighbours loop_graph 2).
Proof. vm_compute. auto. Qed.

Example loop_degree_2 : degree loop_graph 2 = degree ex_graph 2 + 1.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** Ill-formed graphs

    Each graph below changes the running example so that exactly one
    condition fails; the examples check that the other one still holds. *)

(** Vertex 3 has an attribute vector of length 4 instead of 3. *)
Definition bad_dim : graph := {|
  dim   := 3;
  vertex_attrs :=
    [[0; 1; 0]; [1; 1; 0]; [1; 0; 1]; [1; 2; 1; 7]; [0; 1; 0]; [0; 3; 1]];
  edges := edges ex_graph
|}.

Example bad_dim_check :
  attrs_dimb bad_dim = false /\ edges_boundedb bad_dim = true.
Proof. repeat split. Qed.

Example bad_dim_not_wf : wf_graphb bad_dim = false.
Proof. reflexivity. Qed.

(** Edge (5, 6) points to vertex 6, which does not exist. *)
Definition bad_edge : graph := {|
  dim   := 3;
  vertex_attrs := vertex_attrs ex_graph;
  edges := edges ex_graph ++ [(5, 6)]
|}.

Example bad_edge_check :
  attrs_dimb bad_edge = true /\ edges_boundedb bad_edge = false.
Proof. repeat split. Qed.

Example bad_edge_not_wf : wf_graphb bad_edge = false.
Proof. reflexivity. Qed.

(** A well-formed graph with one label too few. *)
Definition bad_labels : dataset := {|
  ds_graph  := ex_graph;
  ds_labels := [0; 1; 0; 1; 1]
|}.

Example bad_labels_not_wf : wf_datasetb bad_labels = false.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** Checker on the running example

    The distance is the sum of absolute differences over all
    attributes, [attr_dist sum_abs_diff ex_graph]; the check is
    [check_attr] with [sum_abs_diff].
    Each verdict is computed, then turned into a statement about the
    relation by the correctness theorem. *)

(** Equal attributes, different labels: vertices 0 and 4. *)
Example ex_unfair_eps0 :
  check_attr ex_dataset sum_abs_diff 0 = Unfair 0 4.
Proof. reflexivity. Qed.

Example ex_violation_eps0 :
  violation_ds ex_dataset (within (attr_dist sum_abs_diff ex_graph) 0) 0 4.
Proof.
  pose proof (check_attr_correct ex_dataset sum_abs_diff 0) as H.
  rewrite ex_unfair_eps0 in H. exact (proj2 H).
Qed.

(** The same pair is a violation for every comparison function with
    [f x x = 0]: vertices 0 and 4 have equal attributes and different
    labels. *)
Example ex_violation_any_f : forall f, attr_cmp_self_zero f ->
  violation_ds ex_dataset (within (attr_dist f ex_graph) 0) 0 4.
Proof.
  intros f Hf. unfold violation_ds, violation. cbn [ds_graph ex_dataset].
  repeat split.
  - rewrite ex_num_vertices. lia.
  - rewrite ex_num_vertices. lia.
  - apply attr_dist_equal_attr; [exact Hf | reflexivity].
  - discriminate.
Qed.

(** The running example's graph with vertex 4 relabelled to 0, so
    that the only pair with equal attributes, (0, 4), agrees. *)
Definition ex_fair_dataset : dataset := {|
  ds_graph  := ex_graph;
  ds_labels := [0; 1; 0; 1; 0; 0]
|}.

Example ex_fair_eps0 :
  check_attr ex_fair_dataset sum_abs_diff 0 = Fair.
Proof. reflexivity. Qed.

Example ex_fair_ds_eps0 :
  fair_ds ex_fair_dataset (within (attr_dist sum_abs_diff ex_graph) 0).
Proof.
  pose proof (check_attr_correct ex_fair_dataset sum_abs_diff 0) as H.
  rewrite ex_fair_eps0 in H. exact (proj2 H).
Qed.

(** A larger threshold makes more pairs similar: at [eps = 1] the
    same dataset is unfair, first at (0, 1) (distance 1). *)
Example ex_unfair_eps1 :
  check_attr ex_fair_dataset sum_abs_diff 1 = Unfair 0 1.
Proof. reflexivity. Qed.

(** One label too few: ill-formed, whatever the distance. *)
Example bad_labels_illformed : forall d eps,
  check_dist bad_labels d eps = IllFormed.
Proof. intros d eps. reflexivity. Qed.

(* ================================================================= *)
(** ** FTU on the running example

    Position 0 is the sensitive attribute; FTU compares the vertices
    on positions 1 and 2 only. *)

Example ex_ftu_unaware : unaware 3 [0] = [1; 2].
Proof. reflexivity. Qed.

(** [eps = 0]: vertices 0 and 1 agree off the sensitive position and
    are labelled differently. *)
Example ex_ftu_unfair_eps0 :
  check_ftu ex_dataset sum_abs_diff [0] 0 = Unfair 0 1.
Proof. reflexivity. Qed.

Example ex_ftu_violation_eps0 :
  violation_ds ex_dataset (within (ftu_dist sum_abs_diff [0] ex_graph) 0) 0 1.
Proof.
  pose proof (check_ftu_correct ex_dataset sum_abs_diff [0] 0) as H.
  rewrite ex_ftu_unfair_eps0 in H. exact (proj2 (proj2 H)).
Qed.

(** The comparison over all attributes calls the same dataset [Fair]
    at [eps = 0] ([ex_fair_eps0]); leaving out the sensitive attribute
    makes 0 and 1 similar. *)
Example ex_ftu_fair_dataset_unfair :
  check_ftu ex_fair_dataset sum_abs_diff [0] 0 = Unfair 0 1.
Proof. reflexivity. Qed.

(** Position 3 is not an attribute position ([dim = 3]): ill-formed. *)
Example ex_ftu_bad_sens : check_ftu ex_dataset sum_abs_diff [3] 0 = IllFormed.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** A given distance on the running example

    The distances are given from outside the data, as a table (e.g.
    an expert's assessment of how similar two individuals are). The
    values are made up and unrelated to the attributes. The table is
    symmetric and every vertex has distance 0 to itself, but it
    violates the triangle inequality: d(0, 3) = 3 > d(0, 1) +
    d(1, 3) = 2. The checker does not need any of these laws. *)

Definition ex_table : list (list nat) :=
  [ [0; 2; 1; 3; 2; 1];
    [2; 0; 1; 0; 1; 3];
    [1; 1; 0; 2; 3; 0];
    [3; 0; 2; 0; 1; 2];
    [2; 1; 3; 1; 0; 2];
    [1; 3; 0; 2; 2; 0] ].

Example ex_table_wf : table_wf 6 ex_table.
Proof. apply table_wfb_iff. reflexivity. Qed.

(** At [eps = 0] the similar pairs (besides each vertex with itself)
    are (1, 3) and (2, 5), both equally labelled. Under
    [attr_dist sum_abs_diff] the same dataset is unfair at [eps = 0]
    (pair (0, 4), [ex_unfair_eps0]): the verdict depends on the
    distance, not on the data alone. *)
Example ex_table_fair_eps0 : check_table ex_dataset ex_table 0 = Fair.
Proof. reflexivity. Qed.

Example ex_table_fair_ds_eps0 :
  fair_ds ex_dataset (within (table_dist ex_table) 0).
Proof.
  pose proof (check_table_correct ex_dataset ex_table 0) as H.
  rewrite ex_table_fair_eps0 in H. exact (proj2 (proj2 H)).
Qed.

(** At [eps = 1] row 0 has no violation; the first is (1, 2),
    distance 1, labels 1 and 0. *)
Example ex_table_unfair_eps1 : check_table ex_dataset ex_table 1 = Unfair 1 2.
Proof. reflexivity. Qed.

Example ex_table_violation_eps1 :
  violation_ds ex_dataset (within (table_dist ex_table) 1) 1 2.
Proof.
  pose proof (check_table_correct ex_dataset ex_table 1) as H.
  rewrite ex_table_unfair_eps1 in H. exact (proj2 (proj2 H)).
Qed.

(** The last row missing: ill-formed, whatever the threshold. *)
Definition ex_table_short : list (list nat) := firstn 5 ex_table.

Example ex_table_short_illformed : forall eps,
  check_table ex_dataset ex_table_short eps = IllFormed.
Proof. intros eps. reflexivity. Qed.

(** Row 2 one entry short: ill-formed, whatever the threshold. *)
Definition ex_table_short_row : list (list nat) :=
  [ [0; 2; 1; 3; 2; 1];
    [2; 0; 1; 0; 1; 3];
    [1; 1; 0; 2; 3];
    [3; 0; 2; 0; 1; 2];
    [2; 1; 3; 1; 0; 2];
    [1; 3; 0; 2; 2; 0] ].

Example ex_table_short_row_illformed : forall eps,
  check_table ex_dataset ex_table_short_row eps = IllFormed.
Proof. intros eps. reflexivity. Qed.

(* ================================================================= *)
(** ** CR on the running example

    Colour refinement from one uniform colour (thesis Ch. 5). The
    expected values were computed by hand. *)

(** Vertices 0 and 1 are similar in every round and labelled
    differently, so the dataset is unfair for every [k]. *)
Example ex_cr_unfair_k0 :
  check_cr ex_dataset 0 = Unfair 0 1.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr_unfair_k1 :
  check_cr ex_dataset 1 = Unfair 0 1.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr_unfair_k2 :
  check_cr ex_dataset 2 = Unfair 0 1.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr_unfair_k3 :
  check_cr ex_dataset 3 = Unfair 0 1.
Proof. vm_compute. reflexivity. Qed.

(** The colour classes per round, as 6 x 6 boolean matrices over
    [all_pairs] (row [i], column [j]): equal colours in the
    algorithm's colouring, computed once per round. By [cr_run_iff],
    entry [(i, j)] is [true] iff [CR ex_graph k i j]. *)
Definition cr_matrix (k : nat) : list bool :=
  let c := cr_run ex_graph (fun _ => []) k in
  map (fun '(i, j) => colour_at c i =? colour_at c j) all_pairs.

Local Notation T := true.
Local Notation F := false.

(** [k = 0]: all pairs. *)
Example ex_cr_classes_k0 : cr_matrix 0 = repeat true 36.
Proof. reflexivity. Qed.

(** [k = 1] (degrees): {0, 1, 3, 4}, {2}, {5}. *)
Example ex_cr_classes_k1 : cr_matrix 1 =
  [ T; T; F; T; T; F;
    T; T; F; T; T; F;
    F; F; T; F; F; F;
    T; T; F; T; T; F;
    T; T; F; T; T; F;
    F; F; F; F; F; T ].
Proof. reflexivity. Qed.

(** [k = 2]: {0, 1, 3}, {2}, {4}, {5}. *)
Example ex_cr_classes_k2 : cr_matrix 2 =
  [ T; T; F; T; F; F;
    T; T; F; T; F; F;
    F; F; T; F; F; F;
    T; T; F; T; F; F;
    F; F; F; F; T; F;
    F; F; F; F; F; T ].
Proof. reflexivity. Qed.

(** [k = 3]: {0, 1}, {2}, {3}, {4}, {5}. *)
Example ex_cr_classes_k3 : cr_matrix 3 =
  [ T; T; F; F; F; F;
    T; T; F; F; F; F;
    F; F; T; F; F; F;
    F; F; F; T; F; F;
    F; F; F; F; T; F;
    F; F; F; F; F; T ].
Proof. reflexivity. Qed.

(** [k = 4]: unchanged. *)
Example ex_cr_classes_k4 : cr_matrix 4 = cr_matrix 3.
Proof. reflexivity. Qed.

(** Vertices 0 and 4 have equal attributes but different structure.
    Both have degree 2, so they are still similar at [k = 1]; they
    split at [k = 2] (vertex 4 has a neighbour of degree 1). Both
    facts are computed by the algorithm and read through
    [cr_run_iff]. *)
Example ex_cr_0_4_k1 : CR ex_graph 1 0 4.
Proof. apply cr_run_iff; [cbn; lia | cbn; lia | reflexivity]. Qed.

Example ex_cr_0_4_k2 : ~ CR ex_graph 2 0 4.
Proof.
  intros H. apply cr_run_iff in H; [| cbn; lia | cbn; lia].
  vm_compute in H. discriminate.
Qed.

(** The same at the level of the relation, without the algorithm:
    at [k = 1] the two are similar because both have degree 2. *)
Example ex_degree_0_4 : degree ex_graph 0 = 2 /\ degree ex_graph 4 = 2.
Proof. split; reflexivity. Qed.

Example ex_CR_0_4_k1 : CR ex_graph 1 0 4.
Proof. apply CR_1_degree. reflexivity. Qed.

(** From the computed verdict to a statement about the relation. *)
Example ex_cr_violation_k3 :
  violation_ds ex_dataset (CR ex_graph 3) 0 1.
Proof.
  pose proof (check_cr_correct ex_dataset 3) as H.
  rewrite ex_cr_unfair_k3 in H. exact (proj2 H).
Qed.

(** The running example's graph with vertex 1 relabelled to 0. At
    [k = 3] the only similar pair of distinct vertices is (0, 1), so
    this dataset is fair. *)
Definition ex_cr_fair_dataset : dataset := {|
  ds_graph  := ex_graph;
  ds_labels := [0; 0; 0; 1; 1; 0]
|}.

Example ex_cr_fair_k3 : check_cr ex_cr_fair_dataset 3 = Fair.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr_fair_ds_k3 : fair_ds ex_cr_fair_dataset (CR ex_graph 3).
Proof.
  pose proof (check_cr_correct ex_cr_fair_dataset 3) as H.
  rewrite ex_cr_fair_k3 in H. exact (proj2 H).
Qed.

(** The stable colouring: the running example is stable after round 3
    ([ex_cr_classes_k4]), so [CR_inf] relates the same pairs as
    [CR ex_graph 3]. *)
Example ex_CR_inf_0_1 : CR_inf ex_graph 0 1.
Proof. apply cr_run_inf_iff; [cbn; lia | cbn; lia | reflexivity]. Qed.

Example ex_CR_inf_0_3 : ~ CR_inf ex_graph 0 3.
Proof.
  intros H. apply cr_run_inf_iff in H; [| cbn; lia | cbn; lia].
  vm_compute in H. discriminate.
Qed.

Example ex_cr_inf_unfair : check_cr_inf ex_dataset = Unfair 0 1.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr_inf_violation : violation_ds ex_dataset (CR_inf ex_graph) 0 1.
Proof.
  pose proof (check_cr_inf_correct ex_dataset) as H.
  rewrite ex_cr_inf_unfair in H. exact (proj2 H).
Qed.

Example ex_cr_inf_fair : check_cr_inf ex_cr_fair_dataset = Fair.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr_inf_fair_ds : fair_ds ex_cr_fair_dataset (CR_inf ex_graph).
Proof.
  pose proof (check_cr_inf_correct ex_cr_fair_dataset) as H.
  rewrite ex_cr_inf_fair in H. exact (proj2 H).
Qed.

(* ================================================================= *)
(** ** A union of two equivalences is not transitive (thesis Ch. 6.1)

    On the running example: FTU with positions 0 and 1 sensitive (so
    only position 2 is compared) at [eps = 0], and [CR] after one round
    (equal degree). Both are equivalences; their union, the relation
    checked when both notions are checked, is not: 2 and 3 agree at
    position 2, 3 and 0 have degree 2, but 2 and 0 differ in both. *)

Definition ex_pos2 : rel := within (ftu_dist sum_abs_diff [0; 1] ex_graph) 0.

Example ex_pos2_equiv : equiv_on 6 ex_pos2.
Proof.
  split; [| split].
  - exact (within_refl _ _ 0 (ftu_dist_self_zero _ [0; 1] ex_graph sum_abs_diff_self_zero)).
  - exact (within_sym _ _ 0 (ftu_dist_sym _ [0; 1] ex_graph sum_abs_diff_sym)).
  - exact (within_0_trans _ _ (ftu_dist_triangle _ [0; 1] ex_graph sum_abs_diff_triangle)).
Qed.

Example ex_CR1_equiv : equiv_on 6 (CR ex_graph 1).
Proof. exact (CR_equiv ex_graph 1). Qed.

Example ex_union_not_trans :
  rel_union ex_pos2 (CR ex_graph 1) 2 3 /\
  rel_union ex_pos2 (CR ex_graph 1) 3 0 /\
  ~ rel_union ex_pos2 (CR ex_graph 1) 2 0.
Proof.
  split; [| split].
  - left. unfold ex_pos2, within. vm_compute. lia.
  - right. apply CR_1_degree. reflexivity.
  - intros [H | H].
    + unfold ex_pos2, within in H. vm_compute in H. lia.
    + apply CR_1_degree in H. discriminate.
Qed.

Example ex_union_not_trans_on : ~ trans_on 6 (rel_union ex_pos2 (CR ex_graph 1)).
Proof.
  intros H. destruct ex_union_not_trans as (H1 & H2 & H3).
  exact (H3 (H 2 3 0 ltac:(lia) ltac:(lia) ltac:(lia) H1 H2)).
Qed.

(* ================================================================= *)
(** ** The comparison functions

    The vectors of vertices 2 and 5 of the running example, [[1; 0; 1]]
    and [[0; 3; 1]], differ by 1, 3 and 0. With [within] and threshold
    [eps]: [sum_abs_diff] bounds the total difference by [eps],
    [max_abs_diff] keeps every attribute within [eps], and
    [count_diff] lets at most [eps] attributes differ. *)

Example cmp_sum_abs_diff :
  sum_abs_diff (attr ex_graph 2) (attr ex_graph 5) = 4.
Proof. reflexivity. Qed.

Example cmp_max_abs_diff :
  max_abs_diff (attr ex_graph 2) (attr ex_graph 5) = 3.
Proof. reflexivity. Qed.

Example cmp_count_diff :
  count_diff (attr ex_graph 2) (attr ex_graph 5) = 2.
Proof. reflexivity. Qed.

(* ================================================================= *)
(** ** Triangles (helper for the triangle and 4-cycle below) *)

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
Theorem Aut_in_triangle : forall g i j,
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

(* ================================================================= *)
(** ** Automorphic equivalence vs. colour refinement: a triangle and a 4-cycle

    Seven vertices, all attributes [[0]]. A triangle 0-1-2 and,
    disconnected from it, a 4-cycle 3-4-5-6. Every vertex has degree
    2, so all pairs are CR-similar in every round; but no
    automorphism maps the triangle to the 4-cycle. The labels follow
    the two components.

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

Definition D_c3c4 : dataset := {|
  ds_graph  := g_c3c4;
  ds_labels := [0; 0; 0; 1; 1; 1; 1]
|}.

Example D_c3c4_wfb : wf_datasetb D_c3c4 = true.
Proof. reflexivity. Qed.

Lemma D_c3c4_wf : wf_dataset D_c3c4.
Proof. apply wf_datasetb_iff. reflexivity. Qed.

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

(** 0 lies on a triangle, 3 does not, so they are not automorphic. *)
Lemma ex_c3c4_not_aut : ~ Aut g_c3c4 0 3.
Proof.
  intros H. apply Aut_in_triangle in H; [| cbn; lia].
  assert (H0 : in_triangle g_c3c4 0) by (apply in_triangleb_iff; reflexivity).
  apply H, in_triangleb_iff in H0. discriminate.
Qed.

(** The label is 0 exactly on the triangle. *)
Lemma c3c4_label_triangle : forall i, i < num_vertices (ds_graph D_c3c4) ->
  label D_c3c4 i = if in_triangleb g_c3c4 i then 0 else 1.
Proof.
  intros i Hi. cbn in Hi.
  do 7 (destruct i as [| i]; [reflexivity |]). lia.
Qed.

(** The dataset is Aut-fair ... *)
Lemma ex_c3c4_aut_fair : fair_ds D_c3c4 (Aut g_c3c4).
Proof.
  intros i j Hi Hj H.
  rewrite (c3c4_label_triangle i Hi), (c3c4_label_triangle j Hj).
  apply Aut_in_triangle in H; [| exact Hi].
  destruct (in_triangleb_spec g_c3c4 i), (in_triangleb_spec g_c3c4 j);
    tauto || reflexivity.
Qed.

(** ... yet the CR checks cannot show it: [check_cr] answers [Unfair]
    for every [k], since the dataset is not CR-fair (a [Fair] verdict
    would prove [Aut]-fairness, [check_cr_proves_Aut_fair]). *)
Lemma ex_c3c4_cr_unfair : forall k, ~ fair_ds D_c3c4 (CR g_c3c4 k).
Proof.
  intros k H. specialize (H 0 3 ltac:(cbn; lia) ltac:(cbn; lia)
                                (ex_c3c4_cr k)).
  discriminate.
Qed.

Lemma ex_c3c4_check_cr : forall k, exists i j, check_cr D_c3c4 k = Unfair i j.
Proof.
  intros k. pose proof (check_cr_correct D_c3c4 k) as H.
  destruct (check_cr D_c3c4 k) as [| i j |].
  - exfalso. exact (H D_c3c4_wf).
  - now exists i, j.
  - exfalso. exact (ex_c3c4_cr_unfair k (proj2 H)).
Qed.

(** The reported pair for k = 1, 2, 3. *)
Example ex_c3c4_check_cr_1 : check_cr D_c3c4 1 = Unfair 0 3.
Proof. vm_compute. reflexivity. Qed.

Example ex_c3c4_check_cr_2 : check_cr D_c3c4 2 = Unfair 0 3.
Proof. vm_compute. reflexivity. Qed.

Example ex_c3c4_check_cr_3 : check_cr D_c3c4 3 = Unfair 0 3.
Proof. vm_compute. reflexivity. Qed.

(** The stable colouring does not separate the triangle from the
    4-cycle either. *)
Example ex_c3c4_cr_inf : check_cr_inf D_c3c4 = Unfair 0 3.
Proof. vm_compute. reflexivity. Qed.

Example ex_c3c4_CR_inf : CR_inf g_c3c4 0 3.
Proof. apply cr_run_inf_iff; [cbn; lia | cbn; lia | reflexivity]. Qed.

(** Nor is the dataset fair for the stable colouring. *)
Example ex_c3c4_CR_inf_unfair : ~ fair_ds D_c3c4 (CR_inf g_c3c4).
Proof.
  intros H. specialize (H 0 3 ltac:(cbn; lia) ltac:(cbn; lia) ex_c3c4_CR_inf).
  discriminate.
Qed.

(* ================================================================= *)
(** ** The structural chain is strict (thesis Ch. 6.2)

    Each inclusion of [structural_chain] is strict: a pair related by
    the coarser relation and not by the finer one, and a dataset fair
    under the finer relation but not under the coarser one. The step
    [Aut] vs. [CR_inf] is the triangle and the 4-cycle above. *)

(** Untrusted helper: [same_nbrs] as a boolean test. *)
Definition same_nbrsb (g : graph) (i j : nat) : bool :=
  forallb (fun v => Bool.eqb (adj g i v && negb (v =? j)) (adj g j v && negb (v =? i)))
          (seq 0 (num_vertices g)).

Lemma same_nbrsb_iff : forall g i j, same_nbrsb g i j = true <-> same_nbrs g i j.
Proof.
  intros g i j. unfold same_nbrsb, same_nbrs. rewrite forallb_forall.
  split; intros H v Hv.
  - assert (Hin : In v (seq 0 (num_vertices g))) by (apply in_seq; lia).
    specialize (H v Hin). apply Bool.eqb_prop in H.
    rewrite <- (Nat.eqb_neq v j), <- (Nat.eqb_neq v i).
    destruct (adj g i v), (adj g j v), (v =? j), (v =? i); simpl in H;
      intuition congruence.
  - apply in_seq in Hv. specialize (H v ltac:(lia)).
    rewrite <- (Nat.eqb_neq v j), <- (Nat.eqb_neq v i) in H.
    apply Bool.eqb_true_iff.
    destruct (adj g i v), (adj g j v), (v =? j), (v =? i); simpl;
      intuition congruence.
Qed.

(** (a) Equality vs. same neighbours: two leaves of a star. *)
Definition g_star : graph := {|
  dim := 0; vertex_attrs := [[]; []; []; []];
  edges := [(0, 1); (0, 2); (0, 3)]
|}.

Definition D_star : dataset := {| ds_graph := g_star; ds_labels := [0; 0; 1; 0] |}.

Example star_same_nbrs_1_2 : same_nbrs g_star 1 2 /\ 1 <> 2.
Proof. split; [apply same_nbrsb_iff; reflexivity | discriminate]. Qed.

Example D_star_fair_eq : wf_dataset D_star /\ fair_ds D_star (@eq nat).
Proof. split; [apply wf_datasetb_iff; reflexivity | apply fair_eq_always]. Qed.

Example D_star_unfair_same_nbrs : ~ fair_ds D_star (same_nbrs g_star).
Proof.
  intros H. specialize (H 1 2 ltac:(cbn; lia) ltac:(cbn; lia)
                          (proj1 star_same_nbrs_1_2)).
  discriminate.
Qed.

(** (b) Same neighbours vs. [Aut]: adjacent vertices 0 and 1 of a
    4-cycle. *)
Definition g_c4 : graph := {|
  dim := 0; vertex_attrs := [[]; []; []; []];
  edges := [(0, 1); (1, 2); (2, 3); (3, 0)]
|}.

Definition D_c4 : dataset := {| ds_graph := g_c4; ds_labels := [0; 1; 0; 1] |}.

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

Example c4_Aut_0_1 : Aut g_c4 0 1.
Proof. exists rot4. split; [exact c4_rot4_automorphism | reflexivity]. Qed.

Example c4_not_same_nbrs_0_1 : ~ same_nbrs g_c4 0 1.
Proof. intros H. apply same_nbrsb_iff in H. vm_compute in H. discriminate. Qed.

Example D_c4_fair_same_nbrs : wf_dataset D_c4 /\ fair_ds D_c4 (same_nbrs g_c4).
Proof.
  apply (check_dataset_fair D_c4 (same_nbrs g_c4) (same_nbrsb g_c4)).
  - intros i j _ _ H. now apply same_nbrsb_iff.
  - vm_compute. reflexivity.
Qed.

Example D_c4_unfair_Aut : ~ fair_ds D_c4 (Aut g_c4).
Proof.
  intros H. specialize (H 0 1 ltac:(cbn; lia) ltac:(cbn; lia) c4_Aut_0_1).
  discriminate.
Qed.

(** (c) [Aut] vs. [CR_inf]: the triangle and the 4-cycle,
    [ex_c3c4_not_aut], [ex_c3c4_CR_inf], [ex_c3c4_aut_fair],
    [ex_c3c4_CR_inf_unfair]. *)

(** (d) [CR_inf] vs. [CR 1]: vertices 0 and 4 of the running example. *)
Example ex_CR_inf_0_4 : ~ CR_inf ex_graph 0 4.
Proof.
  intros H. apply cr_run_inf_iff in H; [| cbn; lia | cbn; lia].
  vm_compute in H. discriminate.
Qed.

Example ex_cr_fair_dataset_CR1_unfair : ~ fair_ds ex_cr_fair_dataset (CR ex_graph 1).
Proof.
  intros H. specialize (H 0 4 ltac:(cbn; lia) ltac:(cbn; lia) ex_CR_0_4_k1).
  discriminate.
Qed.

(** (e) [CR 2] vs. [CR 1]: the same pair, [ex_cr_0_4_k1] and
    [ex_cr_0_4_k2]; a dataset that is fair after two rounds and not
    after one. *)
Definition ex_cr2_dataset : dataset := {|
  ds_graph  := ex_graph;
  ds_labels := [0; 0; 0; 0; 1; 0]
|}.

Example ex_cr2_fair_k2 : check_cr ex_cr2_dataset 2 = Fair.
Proof. vm_compute. reflexivity. Qed.

Example ex_cr2_fair_ds_k2 : fair_ds ex_cr2_dataset (CR ex_graph 2).
Proof. exact (proj2 (check_cr_fair _ _ ex_cr2_fair_k2)). Qed.

Example ex_cr2_CR1_unfair : ~ fair_ds ex_cr2_dataset (CR ex_graph 1).
Proof.
  intros H. specialize (H 0 4 ltac:(cbn; lia) ltac:(cbn; lia) ex_CR_0_4_k1).
  discriminate.
Qed.

Print Assumptions ex_c3c4_cr.
Print Assumptions ex_c3c4_not_aut.
Print Assumptions ex_c3c4_aut_fair.
Print Assumptions ex_c3c4_cr_unfair.
Print Assumptions ex_c3c4_check_cr.
