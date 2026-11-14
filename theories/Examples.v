(** * Examples

    A small running example, and one ill-formed graph per
    well-formedness condition. *)

From Stdlib Require Import List.
Import ListNotations.
From IFGraphData Require Import Graph.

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
