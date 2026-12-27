# IFGraphData

A verified checker for the individual fairness of graph datasets, written in the Rocq Prover. It was developed as part of the Bachelor's thesis *Formal Dataset Verification: Individual Fairness of Graph Datasets* (Daniel Taubkin, TU Berlin, 2026).

A dataset is a graph whose vertices are individuals, each with attributes and a label. It is fair if any two similar individuals have the same label. The user chooses what counts as similar. The checker returns one of three verdicts:

- `Fair`: no two similar individuals have different labels.
- `Unfair i j`: individuals `i` and `j` are similar but have different labels.
- `IllFormed`: the input is not well-formed, for example because a label is missing.

The verdicts are proven correct in Rocq.

## Building

Requires Rocq 9.0.0 and its standard library.

```
make          # compile all files and check every proof
make clean    # remove build artifacts
```

## Checking a dataset

Create a file `MyData.v` in the main folder:

```coq
From Stdlib Require Import List.
Import ListNotations.
From IFGraphData.Core Require Import Graph Checker.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import CRAlgorithm.

Definition my_data : dataset := {|
  ds_graph := {|
    dim := 2;                                  (* attributes per vertex *)
    vertex_attrs := [[0; 3]; [1; 3]; [0; 5]];  (* one list per vertex *)
    edges := [(0, 1); (1, 2)] |};
  ds_labels := [1; 0; 1] |}.                   (* one label per vertex *)

(* Fairness Through Unawareness, attribute 0 is sensitive *)
Compute check_ftu my_data sum_abs_diff [0] 0.  (* Unfair 0 1 *)

(* One round of colour refinement *)
Compute check_cr my_data 1.                    (* Fair *)
```

After `make`, compile it with

```
rocq compile -R theories IFGraphData MyData.v
```

The available checks are:

| Check | Similarity |
| --- | --- |
| `check_ftu` | Attributes, without the sensitive ones (Fairness Through Unawareness) |
| `check_cr`, `check_cr_inf` | Graph structure, by colour refinement with `k` rounds or until it is stable |
| `check_table` | A table of distances computed elsewhere |

To use your own notion of similarity, pass any distance function and a threshold to `check_dist`.

The checker runs inside Rocq and is only suitable for small datasets entered by hand. All values are natural numbers.

## Files

| Path in `theories/` | Content |
| --- | --- |
| `Core/` | Graphs, similarity, fairness and the checker |
| `AttributeNotions/` | Attribute-based similarity |
| `StructuralNotions/` | Structural similarity |
| `Comparisons/` | When fairness under one notion implies fairness under another |
| `Results.v` | The most relevant theorems, with the axioms they depend on (none) |
| `Examples.v` | The running example of the thesis |

`Results.v` is a good place to start reading.

## Use of AI

The code was written with the help of Claude (Anthropic). Much of the proofs is generated; Rocq checks all of them.

## Licence

[MIT](LICENSE)
