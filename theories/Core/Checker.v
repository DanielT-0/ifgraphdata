(** * Checker

    The fairness checker. The checks for users are [check_dist], for
    any distance with a threshold, and [check_table], for a distance
    given as a table. The proofs are in [CheckerProof]. *)

From Stdlib Require Import Arith Bool List.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** The checker's answer. Constructors: [IllFormed]: the input is
    rejected; [Unfair i j]: the pair of vertices [i], [j] is reported
    as a violation; [Fair]: no violation. *)
Inductive verdict := IllFormed | Unfair (i j : nat) | Fair.

(** Inputs: [T]: distance table, row [i] holds the distances from
    vertex [i]; [i], [j]: vertices. Entry [j] of row [i]; [0] out of
    range. *)
Definition table_dist (T : list (list nat)) : dist :=
  fun i j => nth j (nth i T []) 0.

(** Inputs: [n]: number of vertices; [T]: distance table. [T] has
    [n] rows, each of length [n]. *)
Definition table_wf (n : nat) (T : list (list nat)) : Prop :=
  length T = n /\ forall row, In row T -> length row = n.


(* ================================================================= *)
(* ================================================================= *)
(** * Part B: code that runs (nothing below is trusted) *)

(* ================================================================= *)
(** ** Boolean tests *)

(** A boolean similarity test on vertices. *)
Definition brel := nat -> nat -> bool.

(** The test for a distance with a threshold. *)
Definition withinb (d : dist) (eps : nat) : brel := fun i j => d i j <=? eps.

(* ================================================================= *)
(** ** The search *)

(** Inputs: [l]: labels; [r]: test; [i], [j]: vertices. The test
    calls the pair similar and the labels differ (boolean counterpart
    of [Fairness.violation]). *)
Definition violationb (l : nat -> nat) (r : brel) (i j : nat) : bool :=
  r i j && negb (l i =? l j).

(** Inputs: [n], [l], [r]; [i]: row. First [j < n] with
    [violationb l r i j], if any. *)
Definition find_in_row (n : nat) (l : nat -> nat) (r : brel) (i : nat) : option nat :=
  find (violationb l r i) (seq 0 n).

(** Inputs: [n], [l], [r]; [rows]: rows to search. The first hit over
    the given rows. *)
Fixpoint search_rows (n : nat) (l : nat -> nat) (r : brel) (rows : list nat)
  : option (nat * nat) :=
  match rows with
  | [] => None
  | i :: rest =>
      match find_in_row n l r i with
      | Some j => Some (i, j)
      | None => search_rows n l r rest
      end
  end.

(** Inputs: [n]: number of vertices; [l]: labels; [r]: test. The first
    violation, searching row by row, if any. *)
Definition find_violation (n : nat) (l : nat -> nat) (r : brel) : option (nat * nat) :=
  search_rows n l r (seq 0 n).

(* ================================================================= *)
(** ** The checker on datasets *)

(** Inputs: [D]: dataset; [r]: boolean similarity test. Tests
    well-formedness, then searches for a violation. *)
Definition check_dataset (D : dataset) (r : brel) : verdict :=
  if wf_datasetb D then
    match find_violation (num_vertices (ds_graph D)) (label D) r with
    | Some (i, j) => Unfair i j
    | None => Fair
    end
  else IllFormed.

(* ================================================================= *)
(** ** Entry point for a distance with a threshold *)

(** Inputs: [D]: dataset; [d]: distance; [eps]: threshold. Two
    vertices are similar iff their distance is at most [eps]. *)
Definition check_dist (D : dataset) (d : dist) (eps : nat) : verdict :=
  check_dataset D (withinb d eps).

(* ================================================================= *)
(** ** Entry point for a distance given as a table *)

(** Inputs: [n]: number of vertices; [T]: distance table. Boolean
    version of [table_wf]. *)
Definition table_wfb (n : nat) (T : list (list nat)) : bool :=
  (length T =? n) && forallb (fun row => length row =? n) T.

(** Inputs: [D]: dataset; [T]: distance table; [eps]: threshold. The
    shape of [T] is tested first, because a missing entry would be
    read as distance [0]. *)
Definition check_table (D : dataset) (T : list (list nat)) (eps : nat) : verdict :=
  if table_wfb (num_vertices (ds_graph D)) T
  then check_dist D (table_dist T) eps
  else IllFormed.
