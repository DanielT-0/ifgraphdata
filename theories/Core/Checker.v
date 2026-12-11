(** * Checker

    The verified fairness checker (thesis Ch. 4): the trusted
    definitions and the code that runs. The proofs are in
    [CheckerProof].

    Part A holds the trusted definitions: the type [verdict] of the
    checker's answers, and for a distance given as a table, the
    distance [table_dist] it reads and the shape [table_wf] it must
    have.

    Part B is the code that runs. It is not trusted: each check is
    covered by theorems in [CheckerProof] with one guarantee per
    verdict ([_correct]) and completeness on well-formed input
    ([_complete]), stated over the relation alone.

    [find_violation n l r] scans all pairs [i, j < n] and returns the
    first pair that the boolean test [r] calls similar but that is
    labelled differently. [check_dataset] runs it on a dataset after
    testing well-formedness. The user interface is [check_dist]: a
    dataset, a distance (any Rocq function) and a threshold; and
    [check_table]: the same with the distance given as a table, whose
    shape is checked first.

    Cost model of the headers (unary [nat] under [vm_compute]):
    [nth i] costs [i] steps, comparing two numbers costs the smaller
    one, a scan of a list costs its length; [n] vertices, [m] stored
    edges. *)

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
    range (never read on a table accepted by [table_wf]). *)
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
(** ** Boolean tests

    What: a boolean similarity test [brel], and the test [withinb d eps]
    for a distance with a threshold.
    Why: the checker runs a test, not a relation; that the test
    decides the relation on the vertices is a separate proof
    obligation ([CheckerProof.decides]).
    Cost: one evaluation of [d] and one comparison ([<= eps]).
    Lemma: [CheckerProof.withinb_decides]. *)

Definition brel := nat -> nat -> bool.

(** The test for a distance with a threshold. *)
Definition withinb (d : dist) (eps : nat) : brel := fun i j => d i j <=? eps.

(* ================================================================= *)
(** ** The search

    What: the first pair [i, j < n] (row by row) that the test [r]
    calls similar and that [l] labels differently, if any.
    Why: one pair suffices as a counterexample, so the search stops
    at the first violation; [find_violation] knows no notion and no
    relation, only a test.
    Cost: at most [n^2] evaluations of [r], each with two label
    look-ups and one comparison of labels (costs the smaller label;
    the thesis assumes number of labels below [n], which gives [O(n^3)] for the search).
    Lemma: [CheckerProof.find_violation_some_violation],
    [CheckerProof.find_violation_none_fair]. *)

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

(** Inputs: [n]: number of vertices; [l]: labels; [r]: test. *)
Definition find_violation (n : nat) (l : nat -> nat) (r : brel) : option (nat * nat) :=
  search_rows n l r (seq 0 n).

(* ================================================================= *)
(** ** The checker on datasets (internal)

    What: the search on a dataset, after testing that the dataset is
    well-formed. Takes a boolean test; users call [check_dist] (or a
    notion's own [check_*], which goes through [check_dist]).
    Why: the well-formedness test comes first, so no test (and no
    distance) is evaluated on ill-formed input, and every verdict
    includes well-formedness.
    Cost: the well-formedness test ([Graph.wf_datasetb]: [O(m n)] for
    the edges, plus the attribute lengths and the number of labels),
    then the search: at most [n^2] evaluations of [r], each with two
    [label] look-ups ([nth], [<= n] each).
    Lemma: [CheckerProof.check_dataset_fair], [check_dataset_unfair],
    [check_dataset_illformed], [check_dataset_complete]. *)

(** Inputs: [D]: dataset; [r]: boolean similarity test. *)
Definition check_dataset (D : dataset) (r : brel) : verdict :=
  if wf_datasetb D then
    match find_violation (num_vertices (ds_graph D)) (label D) r with
    | Some (i, j) => Unfair i j
    | None => Fair
    end
  else IllFormed.

(* ================================================================= *)
(** ** Entry point for a distance with a threshold

    What: the check for a dataset, a distance [d] and a threshold
    [eps]; the similarity relation is [within d eps] (distance at most
    [eps]). A pair is a violation iff it is similar and labelled
    differently; pairs with distance above [eps] impose nothing.
    Why: the test [withinb d eps] is chosen here, so the theorems
    speak about the relation only; the checker knows no particular
    notion ([d] is arbitrary).
    Cost: as [check_dataset], with at most [n^2] evaluations of [d].
    Lemma: [CheckerProof.check_dist_correct],
    [CheckerProof.check_dist_complete]. *)

(** Inputs: [D]: dataset; [d]: distance; [eps]: threshold. *)
Definition check_dist (D : dataset) (d : dist) (eps : nat) : verdict :=
  check_dataset D (withinb d eps).

(* ================================================================= *)
(** ** Entry point for a distance given as a table

    What: [check_dist] on [table_dist T], after testing the shape of
    [T] ([table_wf]: [n] rows of length [n]).
    Why: a table that is too short would make [table_dist] read its
    default [0] for the missing entries, silently; so a table of the
    wrong shape gets [IllFormed]. No laws are required of the table
    (no symmetry, no zero distance to itself, no triangle inequality).
    Cost: the shape test, [n + 1] length comparisons ([O(n^2)] with
    the lengths), then [check_dist] with at most [n^2] table look-ups
    ([table_dist T i j]: [i + j] steps).
    Lemma: [CheckerProof.table_wfb_iff],
    [CheckerProof.check_table_correct],
    [CheckerProof.check_table_complete]. *)

(** Inputs: [n]: number of vertices; [T]: distance table. *)
Definition table_wfb (n : nat) (T : list (list nat)) : bool :=
  (length T =? n) && forallb (fun row => length row =? n) T.

(** Inputs: [D]: dataset; [T]: distance table; [eps]: threshold. *)
Definition check_table (D : dataset) (T : list (list nat)) (eps : nat) : verdict :=
  if table_wfb (num_vertices (ds_graph D)) T
  then check_dist D (table_dist T) eps
  else IllFormed.
