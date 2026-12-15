(** * Structural

    The views of a graph that structural notions read, and the general
    structural distance (thesis Ch. 4, Ch. 7).

    Part A holds the trusted definitions: the computed views
    (adjacency [adj], [neighbours], [degree]), [drop_attrs], which
    empties every attribute vector, and [struct_dist s g], which
    applies a structural notion [s] to [g] without its attributes.

    Framework rule: a notion counts as structural if its distance is
    [struct_dist s g]. Nothing enforces this; it is a rule of the
    framework. [drop_attrs] makes attributes invisible to [s] by
    construction. That edge order, orientation and duplicate edges do
    not matter is a convention, not a proof: structural notions read
    the graph only through the views.

    Design choices for the views:
    - Graphs are undirected: [adj] accepts an edge in either
      orientation.
    - Duplicate edges, in either orientation, are allowed and
      harmless: every view goes through [adj], which only asks
      whether some matching edge exists.
    - Self-loops are allowed: an edge [(i, i)] makes [i] its own
      neighbour.

    Part B is proved: facts about adjacency and neighbours, the views
    are unchanged by [drop_attrs], and the check [check_struct] for a
    structural notion, with one guarantee per verdict; the trusted
    definitions do not depend on it. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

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
(** ** The structural distance *)

(** Inputs: [g]: graph. [g] with every attribute vector emptied
    and dimension 0; vertices and edges unchanged. *)
Definition drop_attrs (g : graph) : graph :=
  {| dim := 0; vertex_attrs := map (fun _ => []) (vertex_attrs g); edges := edges g |}.

(** Inputs: [s]: the structural notion, a function from a graph to a
    distance; by convention it reads the graph only through [adj],
    [neighbours] and [degree]; [g]: graph. [s] applied to [g]
    without its attributes. *)
Definition struct_dist (s : graph -> dist) (g : graph) : dist := s (drop_attrs g).

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved, and the check with its guarantees (nothing below is
    trusted) *)

(* Imported only after Part A: an untrusted file in scope while the
   trusted definitions are read could shadow a name or a notation. *)
From IFGraphData.Core Require Import Fairness Checker CheckerProof.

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
  intros g i j [_ Hb] H. apply adj_iff in H as [H | H].
  - now apply Hb.
  - apply Hb in H. tauto.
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

(* ================================================================= *)
(** ** Dropping attributes leaves the views unchanged *)

Lemma num_vertices_drop_attrs : forall g,
  num_vertices (drop_attrs g) = num_vertices g.
Proof. intros g. unfold num_vertices, drop_attrs. simpl. apply length_map. Qed.

Lemma adj_drop_attrs : forall g, adj (drop_attrs g) = adj g.
Proof. reflexivity. Qed.

Lemma neighbours_drop_attrs : forall g v,
  neighbours (drop_attrs g) v = neighbours g v.
Proof.
  intros g v. unfold neighbours. now rewrite num_vertices_drop_attrs.
Qed.

Lemma degree_drop_attrs : forall g v,
  degree (drop_attrs g) v = degree g v.
Proof. intros g v. unfold degree. now rewrite neighbours_drop_attrs. Qed.

Lemma wf_graph_drop_attrs : forall g, wf_graph g -> wf_graph (drop_attrs g).
Proof.
  intros g [_ Hb]. split.
  - intros v Hv. simpl in Hv. apply in_map_iff in Hv as (_ & <- & _).
    reflexivity.
  - intros i j Hin. rewrite num_vertices_drop_attrs. now apply Hb.
Qed.

(* ================================================================= *)
(** ** The check

    Dataset, structural notion and threshold in, verdict out: the
    checker ([check_dist]) on [struct_dist s] of the dataset's own
    graph. *)

(** Inputs: [D]: dataset; [s]: structural notion; [eps]: threshold. *)
Definition check_struct (D : dataset) (s : graph -> dist) (eps : nat) : verdict :=
  check_dist D (struct_dist s (ds_graph D)) eps.

(** One guarantee per verdict. *)
Theorem check_struct_correct : forall D s eps,
  match check_struct D s eps with
  | Fair       => wf_dataset D /\ fair_ds D (within (struct_dist s (ds_graph D)) eps)
  | Unfair i j => wf_dataset D /\
                  violation_ds D (within (struct_dist s (ds_graph D)) eps) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof. intros D s eps. apply check_dist_correct. Qed.

(** Completeness on well-formed input. *)
Theorem check_struct_complete : forall D s eps,
  wf_dataset D -> fair_ds D (within (struct_dist s (ds_graph D)) eps) ->
  check_struct D s eps = Fair.
Proof. intros D s eps. apply check_dist_complete. Qed.
