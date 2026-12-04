(** * Examples

    A small running example, one ill-formed graph per
    well-formedness condition, and the checker run on the running
    example with the attribute distance over all attributes (thesis
    Ch. 4 and Ch. 5), with Fairness Through Unawareness (FTU), with a
    distance given as a table (thesis Ch. 4; plus two tables of the
    wrong shape) and with the structural notion CR (thesis Ch. 5).
    At the end,
    separate from the running example: a second small dataset for
    FTU, and a triangle next to a 4-cycle that shows
    that the Aut check via colour refinement is not complete (thesis Ch. 6).

    This file comes last in the build. No file in [theories/] other
    than later example files may import it. *)

From Stdlib Require Import List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness Checker Lists.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import CRSpec CRAlgorithm Automorphism AutViaCR.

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
(** ** Ill-formed graphs

    Each graph below changes the running example so that exactly one
    condition fails; the examples check that the other two still hold. *)

(** Vertex 3 has an attribute vector of length 4 instead of 3. *)
Definition bad_dim : graph := {|
  dim   := 3;
  vertex_attrs :=
    [[0; 1; 0]; [1; 1; 0]; [1; 0; 1]; [1; 2; 1; 7]; [0; 1; 0]; [0; 3; 1]];
  edges := edges ex_graph
|}.

Example bad_dim_check :
  attrs_dimb bad_dim = false /\ edges_boundedb bad_dim = true
  /\ no_self_loopsb bad_dim = true.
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
  attrs_dimb bad_edge = true /\ edges_boundedb bad_edge = false
  /\ no_self_loopsb bad_edge = true.
Proof. repeat split. Qed.

Example bad_edge_not_wf : wf_graphb bad_edge = false.
Proof. reflexivity. Qed.

(** Edge (2, 2) is a self-loop. *)
Definition bad_loop : graph := {|
  dim   := 3;
  vertex_attrs := vertex_attrs ex_graph;
  edges := edges ex_graph ++ [(2, 2)]
|}.

Example bad_loop_check :
  attrs_dimb bad_loop = true /\ edges_boundedb bad_loop = true
  /\ no_self_loopsb bad_loop = false.
Proof. repeat split. Qed.

Example bad_loop_not_wf : wf_graphb bad_loop = false.
Proof. reflexivity. Qed.

(** The predicate is false too, by reflection. *)
Example bad_loop_not_wf_prop : ~ wf_graph bad_loop.
Proof. rewrite <- wf_graphb_iff. discriminate. Qed.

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
    attributes, [attr_dist sum_abs_diff ex_graph].
    Each verdict is computed, then turned into a statement about the
    relation by the correctness theorem. *)

(** Equal attributes, different labels: vertices 0 and 4. *)
Example ex_unfair_eps0 :
  check_dist ex_dataset (attr_dist sum_abs_diff ex_graph) 0 = Unfair 0 4.
Proof. reflexivity. Qed.

Example ex_violation_eps0 :
  violation_ds ex_dataset (within (attr_dist sum_abs_diff ex_graph) 0) 0 4.
Proof.
  pose proof (check_dist_correct ex_dataset (attr_dist sum_abs_diff ex_graph) 0) as H.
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
  check_dist ex_fair_dataset (attr_dist sum_abs_diff ex_graph) 0 = Fair.
Proof. reflexivity. Qed.

Example ex_fair_ds_eps0 :
  fair_ds ex_fair_dataset (within (attr_dist sum_abs_diff ex_graph) 0).
Proof.
  pose proof (check_dist_correct ex_fair_dataset (attr_dist sum_abs_diff ex_graph) 0) as H.
  rewrite ex_fair_eps0 in H. exact (proj2 H).
Qed.

(** A larger threshold makes more pairs similar: at [eps = 1] the
    same dataset is unfair, first at (0, 1) (distance 1). *)
Example ex_unfair_eps1 :
  check_dist ex_fair_dataset (attr_dist sum_abs_diff ex_graph) 1 = Unfair 0 1.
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
Proof. reflexivity. Qed.

Example ex_cr_unfair_k1 :
  check_cr ex_dataset 1 = Unfair 0 1.
Proof. reflexivity. Qed.

Example ex_cr_unfair_k2 :
  check_cr ex_dataset 2 = Unfair 0 1.
Proof. reflexivity. Qed.

Example ex_cr_unfair_k3 :
  check_cr ex_dataset 3 = Unfair 0 1.
Proof. reflexivity. Qed.

(** The similarity classes per round, as 6 x 6 boolean matrices over
    [all_pairs] (row [i], column [j]). *)
Definition cr_matrix (k : nat) : list bool :=
  map (fun '(i, j) => crb ex_graph k i j) all_pairs.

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
    split at [k = 2] (vertex 4 has a neighbour of degree 1). *)
Example ex_cr_0_4_k1 : crb ex_graph 1 0 4 = true.
Proof. reflexivity. Qed.

Example ex_cr_0_4_k2 : crb ex_graph 2 0 4 = false.
Proof. reflexivity. Qed.

(** The same at the level of the relation: at [k = 1] the two are
    similar because both have degree 2. *)
Example ex_degree_0_4 : degree ex_graph 0 = 2 /\ degree ex_graph 4 = 2.
Proof. split; reflexivity. Qed.

Example ex_CR_0_4_k1 : CR ex_graph 1 0 4.
Proof. apply CR_1_degree. reflexivity. Qed.

(** The boolean specification and the colour test agree on all pairs
    for the uniform colouring. *)
Definition cr_spec_matrix (k : nat) : list bool :=
  map (fun '(i, j) => cr_spec ex_graph (fun _ => []) k i j) all_pairs.

Definition crfromb_matrix (k : nat) : list bool :=
  map (fun '(i, j) => crfromb ex_graph (fun _ => []) k i j) all_pairs.

Example ex_cr_spec_agrees :
  map cr_spec_matrix [0; 1; 2; 3] = map crfromb_matrix [0; 1; 2; 3].
Proof. vm_compute. reflexivity. Qed.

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
Proof. reflexivity. Qed.

Example ex_cr_fair_ds_k3 : fair_ds ex_cr_fair_dataset (CR ex_graph 3).
Proof.
  pose proof (check_cr_correct ex_cr_fair_dataset 3) as H.
  rewrite ex_cr_fair_k3 in H. exact (proj2 H).
Qed.

(* ================================================================= *)
(** ** Fairness Through Unawareness (FTU)

    A second dataset, separate from the running example. Four vertices
    with three attributes each; position 2 is the sensitive attribute.
    There are no edges: the attribute notions do not look at them.

<<
    vertex   attributes   label
      0      [1; 0; 0]      1
      1      [1; 0; 1]      0
      2      [0; 3; 0]      0
      3      [3; 3; 1]      1
>>

    Vertices 0 and 1 agree on positions 0 and 1, differ in the
    sensitive position and are labelled differently. No two vertices
    have the same full vector.

    FTU uses all positions but the sensitive ones. It is one example
    notion: a metric in the sense of Dwork et al. may also use the
    sensitive attribute, as the checks with [attr_dist sum_abs_diff] over all
    attributes do. *)

Definition ftu_graph : graph := {|
  dim   := 3;
  vertex_attrs := [[1; 0; 0]; [1; 0; 1]; [0; 3; 0]; [3; 3; 1]];
  edges := []
|}.

Definition D_ftu : dataset := {|
  ds_graph  := ftu_graph;
  ds_labels := [1; 0; 0; 1]
|}.

Example D_ftu_wf : wf_dataset D_ftu.
Proof. apply wf_datasetb_iff. reflexivity. Qed.

(** The FTU positions: everything except position 2. *)
Example ftu_unaware : unaware 3 [2] = [0; 1].
Proof. reflexivity. Qed.

(** FTU, [eps = 0]: vertices 0 and 1 agree off the sensitive position
    and are labelled differently. *)
Example ftu_unfair_eps0 : check_ftu D_ftu sum_abs_diff [2] 0 = Unfair 0 1.
Proof. reflexivity. Qed.

(** Position 3 is not an attribute position ([dim = 3]): ill-formed. *)
Example ftu_bad_sens : check_ftu D_ftu sum_abs_diff [3] 0 = IllFormed.
Proof. reflexivity. Qed.

(** All attributes, [eps = 0]: no two vertices are similar, so the
    dataset is fair. *)
Example ftu_all_fair_eps0 :
  check_dist D_ftu (attr_dist sum_abs_diff (ds_graph D_ftu)) 0 = Fair.
Proof. reflexivity. Qed.

(** All attributes, [eps = 1]: vertices 0 and 1 have distance 1 and
    are similar again. *)
Example ftu_all_unfair_eps1 :
  check_dist D_ftu (attr_dist sum_abs_diff (ds_graph D_ftu)) 1 = Unfair 0 1.
Proof. reflexivity. Qed.

(** From the computed verdict to a statement about the relation. *)
Lemma ftu_violation_eps0 :
  violation_ds D_ftu (within (ftu_dist sum_abs_diff [2] (ds_graph D_ftu)) 0) 0 1.
Proof.
  pose proof (check_ftu_correct D_ftu sum_abs_diff [2] 0) as H.
  rewrite ftu_unfair_eps0 in H. exact (proj2 (proj2 H)).
Qed.

(** And the fair verdict, through its [Fair] case. *)
Lemma ftu_all_fair_ds_eps0 :
  fair_ds D_ftu (within (attr_dist sum_abs_diff (ds_graph D_ftu)) 0).
Proof.
  pose proof (check_dist_correct D_ftu (attr_dist sum_abs_diff (ds_graph D_ftu)) 0) as H.
  rewrite ftu_all_fair_eps0 in H. exact (proj2 H).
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

(** ... yet the check cannot show it: [certify_aut] answers [Unfair]
    for every [k], since the dataset is not CR-fair. *)
Lemma ex_c3c4_cr_unfair : forall k, ~ fair_ds D_c3c4 (CR g_c3c4 k).
Proof.
  intros k H. specialize (H 0 3 ltac:(cbn; lia) ltac:(cbn; lia)
                                (ex_c3c4_cr k)).
  discriminate.
Qed.

Lemma ex_c3c4_certify : forall k, exists i j, certify_aut D_c3c4 k = Unfair i j.
Proof.
  intros k. pose proof (check_cr_correct D_c3c4 k) as H.
  unfold certify_aut. destruct (check_cr D_c3c4 k) as [| i j |].
  - exfalso. exact (H D_c3c4_wf).
  - now exists i, j.
  - exfalso. exact (ex_c3c4_cr_unfair k (proj2 H)).
Qed.

(** The reported pair for k = 1, 2, 3. *)
Example ex_c3c4_certify_1 : certify_aut D_c3c4 1 = Unfair 0 3.
Proof. reflexivity. Qed.

Example ex_c3c4_certify_2 : certify_aut D_c3c4 2 = Unfair 0 3.
Proof. reflexivity. Qed.

Example ex_c3c4_certify_3 : certify_aut D_c3c4 3 = Unfair 0 3.
Proof. reflexivity. Qed.

Print Assumptions ex_c3c4_cr.
Print Assumptions ex_c3c4_not_aut.
Print Assumptions ex_c3c4_aut_fair.
Print Assumptions ex_c3c4_cr_unfair.
Print Assumptions ex_c3c4_certify.
