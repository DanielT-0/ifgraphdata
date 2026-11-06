(** * Base

    Shared definitions for the IFGraphData development: graphs, datasets,
    similarity, and individual fairness. These will be added here,
    following the written definitions in the thesis (Chapter 2). *)

Definition orb (b1:bool) (b2:bool) : bool := (** simple code to check whether my Rocq environment works*)
  match b1 with
  | true => true
  | false => b2
  end.

Example test_orb1: (orb true false) = true.
Proof. simpl. reflexivity. Qed.