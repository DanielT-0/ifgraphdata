(** * CRAlgorithm

    Colour refinement (1-WL), the algorithm (thesis Ch. 5): only the
    code that runs. It computes [CRSpec.same_colour] and
    [CRSpec.same_colour_inf] with Alg. 1 of the thesis, made concrete
    as Grohe et al. 2021 suggest: one naive round at a time (Sec. 2),
    and in every round the multisets are sorted lexicographically and
    labelled by integers (Sec. 4). This is not their quasilinear
    algorithm, which yields only the stable colouring.

    Nothing in this file is trusted, and it states no facts: the
    proofs are in [CRAlgorithmProof], one lemma per step, named in each
    step's header. The only proofs here are the totality proofs that
    the Stdlib sort modules require.

    Cost model of the step headers (unary [nat] under [vm_compute]):
    [nth i] costs [i] steps, comparing two numbers costs the smaller
    one, a scan of a list costs its length. Notation: [n] vertices,
    [m] stored edges (edges stored twice count twice), [d_v] the
    degree of [v], [D] the largest degree, [M] the total length of the
    adjacency lists ([M <= min(2m, n D)]), [K] the number of colour
    classes ([K <= n]). *)

From Stdlib Require Import Arith Bool List Lia Sorted Mergesort Orders.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Checker.

(* ================================================================= *)
(** ** Colourings *)

(** A colouring stores the colour of vertex [u] at position [u]. *)
Definition colouring := list nat.

(** Cost: [u]. *)
Definition colour_at (c : colouring) (u : nat) : nat := nth u c 0.

(* ================================================================= *)
(** ** Step 1: adjacency lists, once per graph

    What: entry [v] is the list of neighbours of [v], sorted, without
    repetitions ([Graph.neighbours g v]).
    Why: the rounds read these lists, not the edges. The obvious way,
    [map (neighbours g) (seq 0 n)], tests every pair of vertices
    against every edge. Here the edges are sorted by their first
    endpoint once and cut into one group per vertex.
    Cost (once per graph): orienting and bounding the edges [O(m n)];
    sorting the [2m] directed edges [O(m log m)] comparisons of
    vertices, [O(n m log m)]; grouping [O((m + n) n)]; sorting and
    deduplicating each group [O(n m log m)] (a group can be longer
    than the degree when edges are stored twice). In all
    [O(n m log m)],
    against [O(n^2 m n)] for the obvious way.
    Lemma: [CRAlgorithmProof.adj_lists_nth]. *)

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
(** ** Step 2: neighbour colours, every round

    What: entry [v] is the list of colours of the neighbours of [v].
    Why: one look-up per entry of the adjacency lists; nothing is
    recomputed from the edges.
    Cost (per round): one [colour_at u] per entry, at most [n] each:
    [O(M n)].
    Lemma: [CRAlgorithmProof.neighbour_colours_spec]. *)

(** Inputs: [adj]: adjacency lists; [c]: colouring. Entry [v]: the
    colours of the neighbours of [v]. *)
Definition neighbour_colours (adj : list (list nat)) (c : colouring) : list (list nat) :=
  map (map (colour_at c)) adj.

(* ================================================================= *)
(** ** Step 3: signatures, every round

    What: entry [v] is the colour of [v] followed by its neighbours'
    colours, sorted: the pair of Kiefer's definition as one list.
    Why: sorting makes equal multisets equal lists (Grohe et al.,
    Sec. 4), so two signatures are compared as lists, not by a search
    for a matching reordering.
    Cost (per round): sorting each list, [O(d_v log d_v)] comparisons
    of colours ([< K]): [O(K M log D)].
    Lemma: [CRAlgorithmProof.round_signatures_spec]. *)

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

    What: the new colouring, entry [v] the number of the signature of
    [v] among the distinct signatures ([0 .. K-1]), and [K].
    Why: sorting the signatures puts equal ones next to each other, so
    one pass numbers them; the obvious way compares each signature
    with all earlier ones, up to [n^2 / 2] comparisons. A second sort
    by vertex puts the numbers back in vertex order.
    Cost (per round): [index_from] [O(n)]; sorting the signatures,
    [O(n log n)] comparisons of lists, each at most [D + 1] colours:
    [O(n log n D K)]; numbering, one list comparison per neighbouring
    pair: [O((n + m) K)]; sorting back by vertex, [O(n log n)]
    comparisons of vertices: [O(n^2 log n)].
    Lemma: [CRAlgorithmProof.relabel_spec]. *)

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

    What: round 0 relabels the initial colouring; then up to [fuel]
    rounds of steps 2 to 4.
    Why: a round that adds no colour class is stable, and so is every
    later one ([CRSpec.stable_at_classes]), so the loop stops there.
    [CR^(k)] runs with fuel [k]; [CR^(∞)] with fuel [n], since round
    [n] is stable ([CRSpec.stable_at_n]).
    Cost: step 1 once, then per round that runs steps 2 to 4,
    [O(M n + K M log D + n log n D K + n^2 log n)], plus one
    comparison of class counts ([<= n]); at most [O(n^2 D log n)]
    per round, since [M <= n D] and [K <= n]. At most [min(fuel, n)]
    rounds run: every round before the early stop adds a colour
    class, starting from 1, and there are at most [n].
    Lemma: [CRAlgorithmProof.run_rounds_represents]; matching
    theorems [CRAlgorithmProof.cr_run_iff] and
    [CRAlgorithmProof.cr_run_inf_iff]. *)

(** Inputs: [adj]: [adj_lists g]; [c]: colouring; [K]: its number of
    classes; [fuel]: rounds left. Stops as soon as a round adds no
    colour class. *)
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

    What: a 0/1 distance (0 iff equal colours) for the checker at
    threshold 0, for [k] rounds and for the stable colouring.
    Why: the colouring is computed once per graph, outside the
    per-pair function; the checker then only compares two colours per
    pair.
    Cost: [cr_run] once, then per pair two [colour_at] ([<= n] each)
    and one comparison ([< K]); at most [n^2] pairs: [O(n^3)] on top of
    [cr_run], plus the checker's own cost ([Checker]).
    Lemma: [CRAlgorithmProof.d_cr_iff_CR],
    [CRAlgorithmProof.d_cr_inf_iff_CR_inf]; the checks'
    guarantees [CRAlgorithmProof.check_cr_correct],
    [check_cr_complete], [check_cr_inf_correct],
    [check_cr_inf_complete]. *)

(** Inputs: [g]: graph; [k]: number of rounds.
    0 if the colours after [k] rounds agree, else 1. *)
Definition d_cr (g : graph) (k : nat) : dist :=
  let c := cr_run g (fun _ => []) k in
  fun i j => if colour_at c i =? colour_at c j then 0 else 1.

(** Inputs: [g]: graph. 0 if the stable colours agree, else 1. *)
Definition d_cr_inf (g : graph) : dist :=
  let c := cr_run g (fun _ => []) (num_vertices g) in
  fun i j => if colour_at c i =? colour_at c j then 0 else 1.

(** Inputs: [D]: dataset; [k]: number of rounds. *)
Definition check_cr (D : dataset) (k : nat) : verdict :=
  check_dist D (d_cr (ds_graph D) k) 0.

(** Inputs: [D]: dataset. The stable colouring, fuel [n]. *)
Definition check_cr_inf (D : dataset) : verdict :=
  check_dist D (d_cr_inf (ds_graph D)) 0.
