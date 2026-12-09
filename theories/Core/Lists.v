(** * Lists

    Generic list functions and lemmas used by the colour refinement
    files. No graph notions.

    Part A holds the trusted definitions used by the CR relation
    ([CRRelation.crfrom_relb]): counting and boolean equality of [nat] lists.

    Part B is proved: their basic facts, and deduplication and
    indexing of lists of [nat] lists, which only the CR colouring
    ([CRColouring]) uses. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** Inputs: [p]: test on elements; [l]: list. Number of elements of
    [l] that satisfy [p]. *)
Definition count (p : nat -> bool) (l : list nat) : nat :=
  length (filter p l).

(** Inputs: [l1], [l2]: lists. [true] iff the lists are equal,
    element by element. *)
Fixpoint list_eqb (l1 l2 : list nat) : bool :=
  match l1, l2 with
  | [], [] => true
  | a :: t1, b :: t2 => (a =? b) && list_eqb t1 t2
  | _, _ => false
  end.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** Counting *)

Lemma count_ext : forall p q l,
  (forall u, In u l -> p u = q u) -> count p l = count q l.
Proof.
  intros p q l H. unfold count. now rewrite (filter_ext_in p q l H).
Qed.

(* ================================================================= *)
(** ** Boolean equality of [nat] lists *)

Lemma list_eqb_true_iff : forall l1 l2, list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| a t IH]; intros [| b u]; simpl; split; intro H;
    try discriminate; try reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply Nat.eqb_eq in H1. apply IH in H2. now subst.
  - injection H as -> ->. rewrite Nat.eqb_refl. simpl. now apply IH.
Qed.

Lemma list_eqb_refl : forall l, list_eqb l l = true.
Proof. intro l. now apply list_eqb_true_iff. Qed.

(** Two mapped lists are equal iff the functions agree pointwise. *)
Lemma list_eqb_map : forall (A : Type) (F G : A -> nat) (l : list A),
  list_eqb (map F l) (map G l) = forallb (fun x => F x =? G x) l.
Proof.
  intros A F G l. induction l as [| x t IH]; simpl.
  - reflexivity.
  - now rewrite IH.
Qed.

(* ================================================================= *)
(** ** Deduplication and indexing *)

(** Remove duplicates (the last occurrence of each element is kept). *)
Fixpoint dedup (l : list (list nat)) : list (list nat) :=
  match l with
  | [] => []
  | s :: t => if existsb (list_eqb s) t then dedup t else s :: dedup t
  end.

(** Position of the first occurrence of [s] in [table] (the length of
    [table] if absent). *)
Fixpoint index_of (s : list nat) (table : list (list nat)) : nat :=
  match table with
  | [] => 0
  | s' :: t => if list_eqb s s' then 0 else S (index_of s t)
  end.

Lemma in_dedup : forall l s, In s l -> In s (dedup l).
Proof.
  induction l as [| x t IH]; intros s Hin.
  - destruct Hin.
  - simpl. destruct (existsb (list_eqb x) t) eqn:E.
    + destruct Hin as [H | H]; [| now apply IH].
      apply IH. apply existsb_exists in E as (y & Hy & Hxy).
      apply list_eqb_true_iff in Hxy. now subst.
    + destruct Hin as [H | H]; [now left | right; now apply IH].
Qed.

(** Looking up the index of a table entry returns that entry. *)
Lemma nth_index_of : forall table s,
  In s table -> nth (index_of s table) table [] = s.
Proof.
  induction table as [| t rest IH]; intros s Hin.
  - destruct Hin.
  - simpl. destruct (list_eqb s t) eqn:E.
    + apply list_eqb_true_iff in E. now subst.
    + apply IH. destruct Hin as [H | H]; [| exact H].
      subst. rewrite list_eqb_refl in E. discriminate.
Qed.

(** [index_of] is injective on the entries of the table. *)
Lemma index_of_inj : forall table s s',
  In s table -> In s' table ->
  index_of s table = index_of s' table -> s = s'.
Proof.
  intros table s s' Hs Hs' E.
  rewrite <- (nth_index_of table s Hs), <- (nth_index_of table s' Hs').
  now rewrite E.
Qed.

(* ================================================================= *)
(** ** Generic list lemmas *)

Lemma forallb_ext_in : forall (A : Type) (p q : A -> bool) l,
  (forall x, In x l -> p x = q x) -> forallb p l = forallb q l.
Proof.
  intros A p q l. induction l as [| a t IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H a (or_introl eq_refl)).
    now rewrite (IH (fun x Hx => H x (or_intror Hx))).
Qed.

(** Entry [v] of a list tabulated over [0 .. n-1]. *)
Lemma nth_map_seq : forall (A : Type) (F : nat -> A) n v d,
  v < n -> nth v (map F (seq 0 n)) d = F v.
Proof.
  intros A F n v d Hv.
  rewrite (nth_indep _ d (F 0)) by (now rewrite length_map, length_seq).
  rewrite map_nth, seq_nth by exact Hv. reflexivity.
Qed.
