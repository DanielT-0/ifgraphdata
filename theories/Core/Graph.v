(** * Graph

    Graphs and datasets, their well-formedness conditions, and basic
    facts about adjacency and neighbourhoods (thesis Ch. 4).

    Part A holds the trusted definitions: graphs and datasets, the
    computed views (adjacency, neighbours, degree) and the
    well-formedness predicates. Part B is proved: computable versions
    of the well-formedness predicates with reflection lemmas, and
    facts about adjacency and neighbours.

    Design choices:
    - Data first, computed views second. A graph is plain data: a
      dimension, one attribute vector per vertex, and an edge list.
      The vertices are [0 .. n-1], where [n = length (vertex_attrs g)].
      Adjacency, neighbours and degree are computed from that data.
    - Graphs are undirected: [adj] accepts an edge in either
      orientation.
    - Edges carry no weights (deliberately postponed).
    - Duplicate edges, in either orientation, are allowed and
      harmless: every view goes through [adj], which only asks
      whether some matching edge exists.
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
(** ** Computed views *)

(** Inputs: [i], [j]: vertices; [e]: stored edge. Does [e] join [i]
    and [j], in either orientation? *)
Definition edge_joins (i j : nat) (e : nat * nat) : bool :=
  let '(a, b) := e in ((a =? i) && (b =? j)) || ((a =? j) && (b =? i)).

(** Inputs: [g]: graph; [i], [j]: vertices. Some edge of [g] joins
    [i] and [j]. *)
Definition adj (g : graph) (i j : nat) : bool :=
  existsb (edge_joins i j) (edges g).

(** Inputs: [g]: graph; [i]: vertex. The vertices adjacent to [i], in
    increasing order. *)
Definition neighbours (g : graph) (i : nat) : list nat :=
  filter (adj g i) (seq 0 (num_vertices g)).

(** Inputs: [g]: graph; [i]: vertex. Number of neighbours of [i]. *)
Definition degree (g : graph) (i : nat) : nat := length (neighbours g i).

(* ================================================================= *)
(** ** Well-formedness

    Inputs: [g]: graph, or [D]: dataset. *)

(** Every attribute vector has length [dim g]. *)
Definition attrs_dim (g : graph) : Prop :=
  forall v, In v (vertex_attrs g) -> length v = dim g.

(** Every edge endpoint is a vertex. *)
Definition edges_bounded (g : graph) : Prop :=
  forall i j, In (i, j) (edges g) -> i < num_vertices g /\ j < num_vertices g.

(** No edge connects a vertex to itself. *)
Definition no_self_loops (g : graph) : Prop :=
  forall i j, In (i, j) (edges g) -> i <> j.

Definition wf_graph (g : graph) : Prop :=
  attrs_dim g /\ edges_bounded g /\ no_self_loops g.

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

Definition no_self_loopsb (g : graph) : bool :=
  forallb (fun '(i, j) => negb (i =? j)) (edges g).

Definition wf_graphb (g : graph) : bool :=
  attrs_dimb g && edges_boundedb g && no_self_loopsb g.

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

Lemma no_self_loopsb_iff : forall g, no_self_loopsb g = true <-> no_self_loops g.
Proof.
  intros g. unfold no_self_loopsb, no_self_loops. rewrite forallb_forall.
  split.
  - intros H i j Hin. specialize (H (i, j) Hin).
    apply negb_true_iff, Nat.eqb_neq in H. exact H.
  - intros H [i j] Hin. specialize (H i j Hin).
    apply negb_true_iff, Nat.eqb_neq. exact H.
Qed.

Lemma wf_graphb_iff : forall g, wf_graphb g = true <-> wf_graph g.
Proof.
  intros g. unfold wf_graphb, wf_graph.
  rewrite !andb_true_iff, attrs_dimb_iff, edges_boundedb_iff, no_self_loopsb_iff.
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

(* ================================================================= *)
(** ** Adjacency *)

Lemma adj_iff : forall g i j,
  adj g i j = true <-> In (i, j) (edges g) \/ In (j, i) (edges g).
Proof.
  intros g i j. unfold adj. rewrite existsb_exists. split.
  - intros [[a b] [Hin H]]. simpl in H.
    apply orb_true_iff in H as [H | H];
      apply andb_true_iff in H as [Ha Hb];
      apply Nat.eqb_eq in Ha, Hb; subst; auto.
  - intros [Hin | Hin].
    + exists (i, j). split; [exact Hin |]. simpl.
      now rewrite !Nat.eqb_refl.
    + exists (j, i). split; [exact Hin |]. simpl.
      rewrite !Nat.eqb_refl. apply orb_true_r.
Qed.

Lemma adj_sym : forall g i j, adj g i j = adj g j i.
Proof.
  intros g i j. unfold adj. induction (edges g) as [| [a b] es IH]; simpl.
  - reflexivity.
  - rewrite IH. f_equal. apply orb_comm.
Qed.

Lemma adj_bounded : forall g i j,
  wf_graph g -> adj g i j = true -> i < num_vertices g /\ j < num_vertices g.
Proof.
  intros g i j [_ [Hb _]] H. apply adj_iff in H as [H | H].
  - now apply Hb.
  - apply Hb in H. tauto.
Qed.

Lemma adj_irrefl : forall g i, wf_graph g -> adj g i i = false.
Proof.
  intros g i [_ [_ Hl]]. destruct (adj g i i) eqn:H; [| reflexivity].
  apply adj_iff in H as [H | H]; exfalso; exact (Hl i i H eq_refl).
Qed.

(* ================================================================= *)
(** ** Neighbours *)

Lemma in_neighbours_iff : forall g i j,
  In j (neighbours g i) <-> j < num_vertices g /\ adj g i j = true.
Proof.
  intros g i j. unfold neighbours. rewrite filter_In, in_seq.
  split; intros [H1 H2]; repeat split; auto; lia.
Qed.

Lemma neighbours_NoDup : forall g i, NoDup (neighbours g i).
Proof.
  intros g i. unfold neighbours. apply NoDup_filter, seq_NoDup.
Qed.

Lemma neighbours_sym : forall g i j,
  wf_graph g -> (In j (neighbours g i) <-> In i (neighbours g j)).
Proof.
  intros g i j Hwf. rewrite !in_neighbours_iff. split.
  - intros [_ H]. rewrite adj_sym in H.
    split; [exact (proj2 (adj_bounded g j i Hwf H)) | exact H].
  - intros [_ H]. rewrite adj_sym in H.
    split; [exact (proj2 (adj_bounded g i j Hwf H)) | exact H].
Qed.
