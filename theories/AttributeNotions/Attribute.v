(** * Attribute

    The general attribute-based similarity notion (thesis Ch. 5).

    Part A holds the trusted definitions: [attr_dist f g] compares the
    full attribute vectors of two vertices with a comparison function
    [f] chosen by the user. A small toolbox offers general, well-known
    comparison functions that many notions use: [sum_abs_diff] (sum of
    absolute differences), [max_abs_diff] (largest absolute difference)
    and [count_diff] (number of differing positions); [apply_on f idx]
    restricts any [f] to the positions [idx]. A comparison function
    specific to one notion is not defined here but in that notion's own
    file in [AttributeNotions/], with the laws it satisfies. The laws a comparison function may have are
    [attr_cmp_self_zero], [attr_cmp_sym] and [attr_cmp_triangle]. A
    relation over all attributes is written [within (attr_dist f g) eps].

    Part B is proved: the three toolbox functions satisfy all three
    laws, [apply_on] keeps them, and [attr_dist f] inherits them from
    [f] (the triangle inequality on a well-formed graph, or for
    [apply_on f idx] on any graph). Equal attributes are always similar
    if [f x x = 0] for all [x]. Its last section is the check
    [check_attr] for an attribute-based notion, which goes through
    [check_dist], with one guarantee per verdict; the trusted
    definitions do not depend on it.

    Framework rule: a notion counts as attribute-based if its distance
    is [attr_dist f g]; nothing enforces this. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** A comparison function: takes two attribute vectors and returns
    how far apart they are. *)
Definition attr_cmp := list nat -> list nat -> nat.

(** Inputs: [f]: comparison function; [g]: graph. The distance of two
    vertices is [f] applied to their attribute vectors. *)
Definition attr_dist (f : attr_cmp) (g : graph) : dist :=
  fun i j => f (attr g i) (attr g j).

(** Inputs: [a], [b]: numbers. Absolute difference. *)
Definition abs_diff (a b : nat) : nat := (a - b) + (b - a).

(** The three comparison functions below take two attribute vectors
    [xs], [ys]. They truncate to the shorter list; the triangle law
    assumes equal lengths. *)

(** A comparison function ([attr_cmp]): the sum of the absolute
    differences, position by position. *)
Fixpoint sum_abs_diff (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => abs_diff x y + sum_abs_diff xs' ys'
  | _, _ => 0
  end.

(** A comparison function ([attr_cmp]): the largest absolute
    difference at any position. *)
Fixpoint max_abs_diff (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => Nat.max (abs_diff x y) (max_abs_diff xs' ys')
  | _, _ => 0
  end.

(** A comparison function ([attr_cmp]): the number of positions
    where the vectors differ. *)
Fixpoint count_diff (xs ys : list nat) : nat :=
  match xs, ys with
  | x :: xs', y :: ys' => (if Nat.eqb x y then 0 else 1) + count_diff xs' ys'
  | _, _ => 0
  end.

(** Inputs: [idx]: attribute positions; [xs]: attribute vector. The
    entries of [xs] at the positions [idx], in the order of [idx]. *)
Definition project (idx xs : list nat) : list nat :=
  map (fun k => nth k xs 0) idx.

(** Inputs: [f]: comparison function; [idx]: attribute positions.
    [f] applied on the positions [idx] only. *)
Definition apply_on (f : attr_cmp) (idx : list nat) : attr_cmp :=
  fun x y => f (project idx x) (project idx y).

(** Laws of a comparison function. Inputs: [f]: comparison function.
    [x], [y], [z] range over attribute vectors. *)
Definition attr_cmp_self_zero (f : attr_cmp) : Prop :=
  forall x, f x x = 0.
Definition attr_cmp_sym (f : attr_cmp) : Prop :=
  forall x y, f x y = f y x.
Definition attr_cmp_triangle (f : attr_cmp) : Prop :=
  forall x y z, length x = length y -> length y = length z ->
                f x z <= f x y + f y z.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved, and the check with its guarantees (nothing below is
    trusted) *)

(* Imported only after Part A: an untrusted file in scope while the
   trusted definitions are read could shadow a name or a notation. *)
From IFGraphData.Core Require Import Fairness Checker CheckerProof.

(* ================================================================= *)
(** ** Absolute difference *)

Lemma abs_diff_sym : forall a b, abs_diff a b = abs_diff b a.
Proof. intros a b. unfold abs_diff. lia. Qed.

Lemma abs_diff_triangle : forall a b c,
  abs_diff a c <= abs_diff a b + abs_diff b c.
Proof. intros a b c. unfold abs_diff. lia. Qed.

(* ================================================================= *)
(** ** Sum of absolute differences *)

Lemma sum_abs_diff_self_zero : attr_cmp_self_zero sum_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite IH. unfold abs_diff. lia.
Qed.

Lemma sum_abs_diff_sym : attr_cmp_sym sum_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite abs_diff_sym, IH. reflexivity.
Qed.

Lemma sum_abs_diff_triangle : attr_cmp_triangle sum_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (abs_diff_triangle x y z). pose proof (IH ys zs H1 H2). lia.
Qed.

(* ================================================================= *)
(** ** Largest absolute difference *)

Lemma max_abs_diff_self_zero : attr_cmp_self_zero max_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite IH. unfold abs_diff. lia.
Qed.

Lemma max_abs_diff_sym : attr_cmp_sym max_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite abs_diff_sym, IH. reflexivity.
Qed.

Lemma max_abs_diff_triangle : attr_cmp_triangle max_abs_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (abs_diff_triangle x y z). pose proof (IH ys zs H1 H2). lia.
Qed.

(* ================================================================= *)
(** ** Number of differing positions *)

Lemma count_diff_self_zero : attr_cmp_self_zero count_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; simpl; [reflexivity |].
  rewrite Nat.eqb_refl, IH. reflexivity.
Qed.

Lemma count_diff_sym : attr_cmp_sym count_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite Nat.eqb_sym, IH. reflexivity.
Qed.

Lemma count_diff_triangle : attr_cmp_triangle count_diff.
Proof.
  intros xs. induction xs as [| x xs IH]; intros [| y ys] [| z zs] H1 H2;
    simpl in *; try discriminate; try lia.
  injection H1 as H1. injection H2 as H2.
  pose proof (IH ys zs H1 H2).
  destruct (Nat.eqb_spec x y), (Nat.eqb_spec y z), (Nat.eqb_spec x z);
    subst; try contradiction; lia.
Qed.

(* ================================================================= *)
(** ** Restriction to positions *)

Lemma length_project : forall idx xs, length (project idx xs) = length idx.
Proof. intros idx xs. unfold project. apply length_map. Qed.

Lemma apply_on_self_zero : forall f idx,
  attr_cmp_self_zero f -> attr_cmp_self_zero (apply_on f idx).
Proof. intros f idx Hf x. apply Hf. Qed.

Lemma apply_on_sym : forall f idx,
  attr_cmp_sym f -> attr_cmp_sym (apply_on f idx).
Proof. intros f idx Hf x y. apply Hf. Qed.

(** Projected vectors all have length [length idx], so no length
    hypotheses are needed. *)
Lemma apply_on_triangle : forall f idx, attr_cmp_triangle f ->
  forall x y z, apply_on f idx x z <= apply_on f idx x y + apply_on f idx y z.
Proof.
  intros f idx Hf x y z. unfold apply_on.
  apply Hf; now rewrite !length_project.
Qed.

(* ================================================================= *)
(** ** The attribute distance *)

(** Equal attributes are similar, for every threshold. *)
Lemma attr_dist_equal_attr : forall f g eps i j,
  attr_cmp_self_zero f ->
  attr g i = attr g j -> within (attr_dist f g) eps i j.
Proof.
  intros f g eps i j Hf H. unfold within, attr_dist.
  rewrite H, Hf. lia.
Qed.

Lemma attr_dist_self_zero : forall f g,
  attr_cmp_self_zero f -> dist_self_zero (num_vertices g) (attr_dist f g).
Proof. intros f g Hf i _. apply Hf. Qed.

Lemma attr_dist_sym : forall f g,
  attr_cmp_sym f -> dist_sym (num_vertices g) (attr_dist f g).
Proof. intros f g Hf i j _ _. apply Hf. Qed.

(** On a well-formed graph all attribute vectors have length [dim g]. *)
Lemma attr_dist_triangle : forall f g,
  attr_cmp_triangle f -> wf_graph g -> dist_triangle (num_vertices g) (attr_dist f g).
Proof.
  intros f g Hf Hwf i j k Hi Hj Hk. unfold attr_dist.
  apply Hf; now rewrite !attr_length.
Qed.

(** With [apply_on] no well-formedness is needed. *)
Lemma attr_dist_apply_on_triangle : forall f idx g,
  attr_cmp_triangle f -> dist_triangle (num_vertices g) (attr_dist (apply_on f idx) g).
Proof.
  intros f idx g Hf i j k _ _ _. unfold attr_dist.
  apply apply_on_triangle, Hf.
Qed.

(* ================================================================= *)
(** ** The check

    Dataset, comparison function and threshold in, verdict out: the
    checker ([check_dist]) on [attr_dist f] of the dataset's own
    graph. *)

(** Inputs: [D]: dataset; [f]: comparison function; [eps]: threshold. *)
Definition check_attr (D : dataset) (f : attr_cmp) (eps : nat) : verdict :=
  check_dist D (attr_dist f (ds_graph D)) eps.

(** One guarantee per verdict. *)
Theorem check_attr_correct : forall D f eps,
  match check_attr D f eps with
  | Fair       => wf_dataset D /\ fair_ds D (within (attr_dist f (ds_graph D)) eps)
  | Unfair i j => wf_dataset D /\
                  violation_ds D (within (attr_dist f (ds_graph D)) eps) i j
  | IllFormed  => ~ wf_dataset D
  end.
Proof. intros D f eps. apply check_dist_correct. Qed.

(** Completeness on well-formed input. *)
Theorem check_attr_complete : forall D f eps,
  wf_dataset D -> fair_ds D (within (attr_dist f (ds_graph D)) eps) ->
  check_attr D f eps = Fair.
Proof. intros D f eps. apply check_dist_complete. Qed.
