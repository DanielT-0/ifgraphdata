(** * Graph

    Graphs and datasets and their well-formedness conditions (thesis
    Ch. 4): data and well-formedness only. The computed views
    (adjacency, neighbours, degree) are in
    [StructuralNotions/Structural], since only structural code reads
    them.

    Part A holds the trusted definitions: graphs and datasets and the
    well-formedness predicates. Part B is proved: computable versions
    of the well-formedness predicates with reflection lemmas.

    Design choices:
    - A graph is plain data: a dimension, one attribute vector per
      vertex, and an edge list. The vertices are [0 .. n-1], where
      [n = length (vertex_attrs g)].
    - Edges carry no weights (deliberately postponed).
    - Well-formedness is not part of the record. It is a separate
      predicate ([wf_graph], [wf_dataset]) with a computable check
      ([wf_graphb], [wf_datasetb]) and a reflection lemma connecting
      the two.
    - Out-of-range defaults ([attr] = [[]], [label] = [0]) never
      matter: every fairness and similarity statement quantifies over
      vertices [i, j < num_vertices]. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(* ================================================================= *)
(** ** Graphs and datasets *)

(** Fields: [dim]: length of every attribute vector; [vertex_attrs]:
    entry [i] is the attribute vector of vertex [i]; [edges]:
    undirected edges, duplicates allowed. *)
Record graph := {
  dim          : nat;
  vertex_attrs : list (list nat);
  edges        : list (nat * nat)
}.

(** Inputs: [g]: graph. Number of vertices. *)
Definition num_vertices (g : graph) : nat := length (vertex_attrs g).

(** Inputs: [g]: graph; [i]: vertex. Attribute vector of [i]; the
    empty list out of range. *)
Definition attr (g : graph) (i : nat) : list nat := nth i (vertex_attrs g) [].

(** Fields: [ds_graph]: graph; [ds_labels]: entry [i] is the label of
    vertex [i]. *)
Record dataset := {
  ds_graph  : graph;
  ds_labels : list nat
}.

(** Inputs: [D]: dataset; [i]: vertex. Label of [i]; [0] out of
    range. *)
Definition label (D : dataset) (i : nat) : nat := nth i (ds_labels D) 0.

(* ================================================================= *)
(** ** Well-formedness

    Inputs: [g]: graph, or [D]: dataset. *)

(** Every attribute vector has length [dim g]. *)
Definition attrs_dim (g : graph) : Prop :=
  forall v, In v (vertex_attrs g) -> length v = dim g.

(** Every edge endpoint is a vertex. *)
Definition edges_bounded (g : graph) : Prop :=
  forall i j, In (i, j) (edges g) -> i < num_vertices g /\ j < num_vertices g.

Definition wf_graph (g : graph) : Prop :=
  attrs_dim g /\ edges_bounded g.

(** The graph is well-formed and there is one label per vertex. *)
Definition wf_dataset (D : dataset) : Prop :=
  wf_graph (ds_graph D) /\ length (ds_labels D) = num_vertices (ds_graph D).

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** Computable well-formedness *)

(** Computable versions, one per condition. *)

Definition attrs_dimb (g : graph) : bool :=
  forallb (fun v => length v =? dim g) (vertex_attrs g).

Definition edges_boundedb (g : graph) : bool :=
  forallb (fun '(i, j) => (i <? num_vertices g) && (j <? num_vertices g))
          (edges g).

Definition wf_graphb (g : graph) : bool :=
  attrs_dimb g && edges_boundedb g.

Definition wf_datasetb (D : dataset) : bool :=
  wf_graphb (ds_graph D)
  && (length (ds_labels D) =? num_vertices (ds_graph D)).

(** Each check agrees with its predicate. *)

Lemma attrs_dimb_iff : forall g, attrs_dimb g = true <-> attrs_dim g.
Proof.
  intros g. unfold attrs_dimb, attrs_dim. rewrite forallb_forall.
  split; intros H v Hv; specialize (H v Hv).
  - now apply Nat.eqb_eq.
  - now apply Nat.eqb_eq.
Qed.

Lemma edges_boundedb_iff : forall g, edges_boundedb g = true <-> edges_bounded g.
Proof.
  intros g. unfold edges_boundedb, edges_bounded. rewrite forallb_forall.
  split.
  - intros H i j Hin. specialize (H (i, j) Hin).
    apply andb_true_iff in H as [Hi Hj].
    apply Nat.ltb_lt in Hi, Hj. auto.
  - intros H [i j] Hin. specialize (H i j Hin) as [Hi Hj].
    apply andb_true_iff. split; now apply Nat.ltb_lt.
Qed.

Lemma wf_graphb_iff : forall g, wf_graphb g = true <-> wf_graph g.
Proof.
  intros g. unfold wf_graphb, wf_graph.
  rewrite !andb_true_iff, attrs_dimb_iff, edges_boundedb_iff.
  tauto.
Qed.

Lemma wf_graphb_spec : forall g, reflect (wf_graph g) (wf_graphb g).
Proof. intros g. apply iff_reflect. symmetry. apply wf_graphb_iff. Qed.

Lemma wf_datasetb_iff : forall D, wf_datasetb D = true <-> wf_dataset D.
Proof.
  intros D. unfold wf_datasetb, wf_dataset.
  rewrite andb_true_iff, wf_graphb_iff, Nat.eqb_eq. tauto.
Qed.

Lemma wf_datasetb_spec : forall D, reflect (wf_dataset D) (wf_datasetb D).
Proof. intros D. apply iff_reflect. symmetry. apply wf_datasetb_iff. Qed.

Lemma attr_length : forall g i,
  wf_graph g -> i < num_vertices g -> length (attr g i) = dim g.
Proof.
  intros g i [Hdim _] Hi. apply Hdim. now apply nth_In.
Qed.
