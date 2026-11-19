(** * WLAlgorithm

    Colour refinement by iteration (thesis Sec. 6.2) and its
    correctness against the specification [WL] (Sec. 6.3).

    Colours are natural numbers. One round gives every vertex a
    signature, its own colour followed by one neighbour count per
    vertex of the graph, and then replaces every distinct signature by
    a number ([relabel]). The test [wlb] compares the colours after
    [k] rounds.

    Headline theorems: [wl_decides] and [WLstruct_decides]. The proof
    goes through the boolean [wl_specb] of [WLSpec]. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Checker Lists.
From IFGraphData.StructuralNotions Require Import WLSpec.

(* ================================================================= *)
(** ** Implementation *)

(** A colouring stores the colour of vertex [v] at position [v]. *)
Definition colouring := list nat.

Definition col_at (c : colouring) (v : nat) : nat := nth v c 0.

(** Replace every signature by its index among the distinct ones. *)
Definition relabel (sigs : list (list nat)) : colouring :=
  let table := dedup sigs in
  map (fun s => index_of s table) sigs.

(** Signature of [v]: its colour, then for every vertex [x] in order
    the number of neighbours of [v] that have the colour of [x]. *)
Definition signature (g : graph) (c : colouring) (v : nat) : list nat :=
  col_at c v ::
  map (fun x => count (fun u => col_at c u =? col_at c x) (neighbours g v))
      (seq 0 (num_vertices g)).

Fixpoint wl_colouring (g : graph) (c0 : nat -> list nat) (k : nat)
  : colouring :=
  match k with
  | 0 => relabel (map c0 (seq 0 (num_vertices g)))
  | S k' =>
      let c := wl_colouring g c0 k' in
      relabel (map (signature g c) (seq 0 (num_vertices g)))
  end.

(** The test: equal colours after [k] rounds. *)
Definition wlb (g : graph) (c0 : nat -> list nat) (k : nat) : brel :=
  let c := wl_colouring g c0 k in fun i j => col_at c i =? col_at c j.

Definition wlstructb (g : graph) (k : nat) : brel := wlb g (fun _ => []) k.

(* ================================================================= *)
(** ** Relabelling: equal numbers iff equal signatures *)

Lemma col_at_relabel : forall sigs a, a < length sigs ->
  col_at (relabel sigs) a = index_of (nth a sigs []) (dedup sigs).
Proof.
  intros sigs a Ha. unfold col_at, relabel.
  rewrite (nth_indep _ 0 (index_of [] (dedup sigs)))
    by (now rewrite length_map).
  apply (map_nth (fun s => index_of s (dedup sigs))).
Qed.

Lemma relabel_eq : forall sigs a b,
  a < length sigs -> b < length sigs ->
  (col_at (relabel sigs) a =? col_at (relabel sigs) b)
  = list_eqb (nth a sigs []) (nth b sigs []).
Proof.
  intros sigs a b Ha Hb. apply eq_true_iff_eq.
  rewrite Nat.eqb_eq, list_eqb_true_iff.
  rewrite (col_at_relabel sigs a Ha), (col_at_relabel sigs b Hb).
  split.
  - apply index_of_inj; apply in_dedup; now apply nth_In.
  - now intros ->.
Qed.

(** The same for a list of signatures tabulated over the vertices. *)
Lemma relabel_tab_eq : forall n (F : nat -> list nat) v w,
  v < n -> w < n ->
  (col_at (relabel (map F (seq 0 n))) v =? col_at (relabel (map F (seq 0 n))) w)
  = list_eqb (F v) (F w).
Proof.
  intros n F v w Hv Hw.
  rewrite relabel_eq by (now rewrite length_map, length_seq).
  now rewrite !nth_map_seq.
Qed.

(* ================================================================= *)
(** ** One refinement round *)

(** Equal signatures are the step clause: same colour and, for every
    vertex [x], equally many neighbours with the colour of [x]. *)
Lemma list_eqb_signature : forall g c v w,
  list_eqb (signature g c v) (signature g c w) =
  (col_at c v =? col_at c w) &&
  forallb (fun x =>
    count (fun u => col_at c u =? col_at c x) (neighbours g v) =?
    count (fun u => col_at c u =? col_at c x) (neighbours g w))
    (seq 0 (num_vertices g)).
Proof.
  intros g c v w. unfold signature. cbn [list_eqb].
  now rewrite list_eqb_map.
Qed.

(** If [c] agrees with a boolean relation [S0] on the vertices, then
    one round on [c] agrees with the step clause for [S0]. *)
Lemma step_correct : forall g (c : colouring) (S0 : nat -> nat -> bool) v w,
  (forall a b, a < num_vertices g -> b < num_vertices g ->
     (col_at c a =? col_at c b) = S0 a b) ->
  v < num_vertices g -> w < num_vertices g ->
  (col_at (relabel (map (signature g c) (seq 0 (num_vertices g)))) v =?
   col_at (relabel (map (signature g c) (seq 0 (num_vertices g)))) w)
  = S0 v w &&
    forallb (fun x =>
      count (fun u => S0 u x) (neighbours g v) =?
      count (fun u => S0 u x) (neighbours g w))
      (seq 0 (num_vertices g)).
Proof.
  intros g c S0 v w Hc Hv Hw.
  rewrite (relabel_tab_eq _ _ v w Hv Hw), list_eqb_signature.
  rewrite (Hc v w Hv Hw). f_equal.
  apply forallb_ext_in. intros x Hx. apply in_seq in Hx.
  assert (E : forall i,
    count (fun u => col_at c u =? col_at c x) (neighbours g i)
    = count (fun u => S0 u x) (neighbours g i)).
  { intros i. apply count_ext. intros u Hu.
    apply in_neighbours_iff in Hu. apply Hc; [tauto | lia]. }
  now rewrite !E.
Qed.

(* ================================================================= *)
(** ** Correctness *)

(** The colour test agrees with [wl_specb] on the vertices. *)
Theorem wl_colouring_correct : forall g c0 k v w,
  v < num_vertices g -> w < num_vertices g ->
  wlb g c0 k v w = wl_specb g c0 k v w.
Proof.
  intros g c0 k. unfold wlb.
  induction k as [| k IH]; intros v w Hv Hw; cbn [wl_colouring wl_specb].
  - now apply relabel_tab_eq.
  - now apply step_correct.
Qed.

(** The colour test decides the specification. *)
Theorem wl_decides : forall g c0 k,
  decides (num_vertices g) (WL g c0 k) (wlb g c0 k).
Proof.
  intros g c0 k. split; intros i j Hi Hj H.
  - apply wl_specb_iff. now rewrite <- wl_colouring_correct.
  - rewrite wl_colouring_correct by assumption. now apply wl_specb_iff.
Qed.

Theorem WLstruct_decides : forall g k,
  decides (num_vertices g) (WLstruct g k) (wlstructb g k).
Proof. intros g k. apply wl_decides. Qed.
