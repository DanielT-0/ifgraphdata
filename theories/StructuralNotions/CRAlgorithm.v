(** * CRAlgorithm

    Colour refinement (1-WL), the algorithm. It computes the colours
    of [CRSpec] round by round. The checks are [check_cr] and [check_cr_inf]. The
    proofs are in [CRAlgorithmProof]. *)

From Stdlib Require Import Arith Bool List Lia Sorted Mergesort Orders.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Checker.
From IFGraphData.StructuralNotions Require Import Structural.

(* ================================================================= *)
(** ** Colourings *)

(** A colouring stores the colour of vertex [u] at position [u]. *)
Definition colouring := list nat.

(** The colour of vertex [u]. *)
Definition colour_at (c : colouring) (u : nat) : nat := nth u c 0.

(* ================================================================= *)
(** ** Step 1: adjacency lists, once per graph

    The edges are sorted by their first endpoint and cut into one
    list of neighbours per vertex. *)

(** Pairs of numbers by their first component (a vertex). *)
Module VertexLe <: TotalLeBool.
  Definition t := (nat * nat)%type.
  Definition leb (p q : t) : bool := fst p <=? fst q.
  Lemma leb_total : forall p q, leb p q = true \/ leb q p = true.
  Proof. intros p q. unfold leb. rewrite !Nat.leb_le. lia. Qed.
End VertexLe.
Module VertexSort := Sort VertexLe.

(** Numbers: sorts the neighbour lists here and the neighbour colours
    in step 3. *)
Module ColourLe <: TotalLeBool.
  Definition t := nat.
  Definition leb : t -> t -> bool := Nat.leb.
  Lemma leb_total : forall x y, leb x y = true \/ leb y x = true.
  Proof.
    intros x y. unfold leb. rewrite !Nat.leb_le. lia.
  Qed.
End ColourLe.
Module ColourSort := Sort ColourLe.

(** Inputs: [g]: graph. Every edge in both orientations, only
    endpoints [< num_vertices g]. *)
Definition directed_edges (g : graph) : list (nat * nat) :=
  filter (fun '(a, b) => (a <? num_vertices g) && (b <? num_vertices g))
         (flat_map (fun '(a, b) => [(a, b); (b, a)]) (edges g)).

(** Inputs: [v]: vertex; [l]: pairs. The second components of the
    leading pairs with first component [v], and the rest of [l]. *)
Fixpoint take_neighbours (v : nat) (l : list (nat * nat)) : list nat * list (nat * nat) :=
  match l with
  | (a, x) :: t =>
      if a =? v then (let (xs, r) := take_neighbours v t in (x :: xs, r)) else ([], l)
  | [] => ([], [])
  end.

(** Inputs: [v]: first vertex; [cnt]: number of vertices; [l]: pairs
    sorted by first component. Entry [i]: second components for
    vertex [v + i]. *)
Fixpoint group_by_vertex (v cnt : nat) (l : list (nat * nat)) : list (list nat) :=
  match cnt with
  | 0 => []
  | S cnt' => let (xs, r) := take_neighbours v l in xs :: group_by_vertex (S v) cnt' r
  end.

(** Remove repeated elements of a sorted list; [x] is the last kept one. *)
Fixpoint dedup_after (x : nat) (l : list nat) : list nat :=
  match l with
  | [] => []
  | y :: t => if x =? y then dedup_after x t else y :: dedup_after y t
  end.

Definition dedup_sorted (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: t => x :: dedup_after x t
  end.

(** Inputs: [g]: graph. Entry [v]: the neighbours of [v], sorted,
    without repetitions. *)
Definition adj_lists (g : graph) : list (list nat) :=
  map (fun ns => dedup_sorted (ColourSort.sort ns))
      (group_by_vertex 0 (num_vertices g) (VertexSort.sort (directed_edges g))).

(* ================================================================= *)
(** ** Step 2: neighbour colours, every round *)

(** Inputs: [adj]: adjacency lists; [c]: colouring. Entry [v]: the
    colours of the neighbours of [v]. *)
Definition neighbour_colours (adj : list (list nat)) (c : colouring) : list (list nat) :=
  map (map (colour_at c)) adj.

(* ================================================================= *)
(** ** Step 3: signatures, every round

    The signature of a vertex is its colour followed by its
    neighbours' colours, sorted so that equal multisets give equal
    lists. *)

(** Inputs: [p]: a colour and its neighbours' colours. *)
Definition signature (p : nat * list nat) : list nat := fst p :: ColourSort.sort (snd p).

(** Inputs: [c]: colouring; [nc]: neighbour colours. *)
Definition signatures (c : colouring) (nc : list (list nat)) : list (list nat) :=
  map signature (combine c nc).

(** Inputs: [adj]: [adj_lists g]; [c]: colouring. The signatures of
    one round. *)
Definition round_signatures (adj : list (list nat)) (c : colouring) : list (list nat) :=
  signatures c (neighbour_colours adj c).

(* ================================================================= *)
(** ** Step 4: relabelling, every round

    Each signature is replaced by a number, the same for equal
    signatures. Sorting puts equal signatures next to each other, so
    one pass numbers them; a second sort restores the vertex order.
    Without the numbering, colours would grow exponentially with the
    rounds. *)

(** Lexicographic order on lists of numbers. *)
Fixpoint lex_leb (a b : list nat) : bool :=
  match a, b with
  | [], _ => true
  | _ :: _, [] => false
  | x :: a', y :: b' => (x <? y) || ((x =? y) && lex_leb a' b')
  end.

(** Used by [lex_leb_total] (totality for the sort module). *)
Lemma lex_leb_cons : forall x y a b,
  lex_leb (x :: a) (y :: b) = true <-> x < y \/ (x = y /\ lex_leb a b = true).
Proof.
  intros. simpl. rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq.
  reflexivity.
Qed.

Lemma lex_leb_total : forall a b, lex_leb a b = true \/ lex_leb b a = true.
Proof.
  induction a as [| x a IH]; intros [| y b]; auto.
  rewrite !lex_leb_cons. destruct (Nat.lt_trichotomy x y) as [H | [-> | H]]; auto.
  destruct (IH b); auto.
Qed.

(** (signature, vertex) pairs by signature. *)
Module SignatureLe <: TotalLeBool.
  Definition t := (list nat * nat)%type.
  Definition leb (p q : t) : bool := lex_leb (fst p) (fst q).
  Lemma leb_total : forall p q, leb p q = true \/ leb q p = true.
  Proof. intros p q. apply lex_leb_total. Qed.
End SignatureLe.
Module SignatureSort := Sort SignatureLe.

(** Inputs: [i]: first index; [l]: list. Each element with its index. *)
Fixpoint index_from {A : Type} (i : nat) (l : list A) : list (A * nat) :=
  match l with
  | [] => []
  | x :: t => (x, i) :: index_from (S i) t
  end.

(** Inputs: [prev]: previous signature; [k]: its number; [l]:
    (signature, vertex) pairs, sorted by signature. Numbers the
    entries: the same number as the previous entry for an equal
    signature, the next number otherwise. Also returns the last
    number. *)
Fixpoint number_classes (prev : list nat) (k : nat) (l : list (list nat * nat))
  : list ((list nat * nat) * nat) * nat :=
  match l with
  | [] => ([], k)
  | (s, v) :: t =>
      let k' := if list_eq_dec Nat.eq_dec s prev then k else S k in
      let (out, kf) := number_classes s k' t in
      (((s, v), k') :: out, kf)
  end.

(** (vertex, number) of a numbered entry. *)
Definition vertex_and_class (e : (list nat * nat) * nat) : nat * nat := (snd (fst e), snd e).

(** Inputs: [sigs]: entry [v] is the signature of vertex [v].
    Returns the colouring (entry [v]: the number of the signature of
    [v]) and the number of colour classes. *)
Definition relabel (sigs : list (list nat)) : colouring * nat :=
  match SignatureSort.sort (index_from 0 sigs) with
  | [] => ([], 0)
  | (s, v) :: rest =>
      let (out, kf) := number_classes s 0 ((s, v) :: rest) in
      (map snd (VertexSort.sort (map vertex_and_class out)), S kf)
  end.

(* ================================================================= *)
(** ** Step 5: rounds with early stop

    Round 0 relabels the initial colouring; then steps 2 to 4 repeat.
    A round that adds no colour class is stable, so the loop stops
    there. *)

(** Inputs: [adj]: [adj_lists g]; [c]: colouring; [K]: its number of
    classes; [fuel]: rounds left. *)
Fixpoint run_rounds (adj : list (list nat)) (c : colouring) (K : nat) (fuel : nat)
  : colouring :=
  match fuel with
  | 0 => c
  | S f =>
      let (c', K') := relabel (round_signatures adj c) in
      if K' <=? K then c else run_rounds adj c' K' f
  end.

(** Inputs: [g]: graph; [c0]: initial colouring; [fuel]: number of
    rounds. *)
Definition cr_run (g : graph) (c0 : nat -> list nat) (fuel : nat) : colouring :=
  let (c, K) := relabel (map c0 (seq 0 (num_vertices g))) in
  run_rounds (adj_lists g) c K fuel.

(* ================================================================= *)
(** ** Colour refinement as a distance, and the checks

    The colouring is computed once per graph, not once per pair. *)

(** Inputs: [g]: graph; [k]: number of rounds.
    0 if the colours after [k] rounds agree, else 1. *)
Definition d_cr (g : graph) (k : nat) : dist :=
  let c := cr_run g (fun _ => []) k in
  fun i j => if colour_at c i =? colour_at c j then 0 else 1.

(** Inputs: [g]: graph. 0 if the stable colours agree, else 1. The
    colouring is stable after [num_vertices g] rounds
    ([CRSpec.stable_at_n]). *)
Definition d_cr_inf (g : graph) : dist :=
  let c := cr_run g (fun _ => []) (num_vertices g) in
  fun i j => if colour_at c i =? colour_at c j then 0 else 1.

(** Inputs: [D]: dataset; [k]: number of rounds. *)
Definition check_cr (D : dataset) (k : nat) : verdict :=
  check_struct D (fun g => d_cr g k) 0.

(** Inputs: [D]: dataset. Uses the stable colouring. *)
Definition check_cr_inf (D : dataset) : verdict :=
  check_struct D d_cr_inf 0.
