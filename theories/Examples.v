(** * Examples

    A small running example, one ill-formed graph per
    well-formedness condition, and the checker run on the running
    example with the feature notion (thesis Ch. 5 and Sec. 4.3).

    This file comes last in the build. No file in [theories/] other
    than later example files may import it. *)

From Stdlib Require Import List.
Import ListNotations.
From IFGraphData Require Import Graph Similarity Fairness Checker FeatureSim.

(* ================================================================= *)
(** ** Running example

    Six vertices with two attributes each. A triangle 0-1-2, joined
    to the path 2-3-4-5.

<<
        0
       / \
      1---2---3---4---5
>>
*)

Definition ex_graph : graph := {|
  dim   := 2;
  attrs := [[1; 0]; [1; 1]; [0; 1]; [2; 1]; [1; 0]; [0; 2]];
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

Example ex_attr_3 : attr ex_graph 3 = [2; 1].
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
  dim   := 2;
  attrs := attrs ex_graph;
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

(** Vertex 3 has an attribute vector of length 3 instead of 2. *)
Definition bad_dim : graph := {|
  dim   := 2;
  attrs := [[1; 0]; [1; 1]; [0; 1]; [2; 1; 7]; [1; 0]; [0; 2]];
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
  dim   := 2;
  attrs := attrs ex_graph;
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
  dim   := 2;
  attrs := attrs ex_graph;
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

    With [idx = [0; 1]] both attributes count. Each verdict is
    computed, then turned into a statement about the relation by the
    correctness theorems. *)

(** Equal attributes, different labels: vertices 0 and 4. *)
Example ex_unfair_eps0 :
  check_dataset ex_dataset (featb ex_graph [0; 1] 0) = Unfair 0 4.
Proof. reflexivity. Qed.

Example ex_violation_eps0 :
  violation (num_vertices ex_graph) (label ex_dataset) (Feat ex_graph [0; 1] 0) 0 4.
Proof.
  apply (check_dataset_unfair ex_dataset _ (featb ex_graph [0; 1] 0)).
  - apply feat_decides.
  - reflexivity.
Qed.

(** The running example's graph with vertex 4 relabelled to 0, so
    that the only pair with equal attributes, (0, 4), agrees. *)
Definition ex_fair_dataset : dataset := {|
  ds_graph  := ex_graph;
  ds_labels := [0; 1; 0; 1; 0; 0]
|}.

Example ex_fair_eps0 :
  check_dataset ex_fair_dataset (featb ex_graph [0; 1] 0) = Fair.
Proof. reflexivity. Qed.

Example ex_fair_ds_eps0 : fair_ds ex_fair_dataset (Feat ex_graph [0; 1] 0).
Proof.
  apply (check_dataset_fair ex_fair_dataset _ (featb ex_graph [0; 1] 0)).
  - apply feat_decides.
  - reflexivity.
Qed.

(** A larger threshold makes more pairs similar: at [eps = 1] the
    same dataset is unfair, first at (0, 1) (distance 1). *)
Example ex_unfair_eps1 :
  check_dataset ex_fair_dataset (featb ex_graph [0; 1] 1) = Unfair 0 1.
Proof. reflexivity. Qed.

(** One label too few: ill-formed, whatever the test. *)
Example bad_labels_illformed : forall r,
  check_dataset bad_labels r = IllFormed.
Proof. intros r. reflexivity. Qed.
