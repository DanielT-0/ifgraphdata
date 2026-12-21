(** * CRLists

    List facts for the colour refinement proofs ([CRSpec] Part B,
    [CRAlgorithmProof], [StructuralChainStrict]). No graph notions.
    Nothing in this file is trusted, and nothing in it runs: its
    definitions are used in proofs only. Grouped by what they serve:

    - Specification facts: [reorder_match R a b] says that some
      reordering of [b] matches [a] element by element under [R], the
      shape of the multiset clause of [CRSpec.same_colour]; for an
      equivalence [R] it is decidable ([reorder_match_dec]).
    - Class counting: [class_reps eqb n] lists the [i < n] that come
      first in their class under a boolean equivalence [eqb]; their
      number is the number of classes ([CRSpec.num_classes]).
    - Algorithm steps: sorted lists that are reorderings of each other
      are equal (steps 1, 3, 4), filters (step 1), tabulated lists
      (round 0). *)

From Stdlib Require Import Arith Bool List Lia Permutation Sorted.
Import ListNotations.

(* ================================================================= *)
(** ** Specification facts: element-wise relations *)

(** [Forall2] facts for the step clause of [same_colour]. *)

Lemma Forall2_impl_in : forall (A B : Type) (R R' : A -> B -> Prop) a b,
  (forall x y, In x a -> In y b -> R x y -> R' x y) ->
  Forall2 R a b -> Forall2 R' a b.
Proof.
  intros A B R R' a b H HF. induction HF as [| x y a b Hxy _ IH].
  - constructor.
  - constructor.
    + apply H; [now left | now left | exact Hxy].
    + apply IH. intros x' y' Hx Hy. apply H; now right.
Qed.

Lemma Forall2_all_in : forall (A B : Type) (R : A -> B -> Prop) a b,
  length a = length b ->
  (forall x y, In x a -> In y b -> R x y) -> Forall2 R a b.
Proof.
  intros A B R a. induction a as [| x a IH]; intros [| y b] Hl H;
    try discriminate; constructor.
  - apply H; now left.
  - apply IH; [simpl in Hl; lia |]. intros x' y' Hx Hy. apply H; now right.
Qed.

Lemma Forall2_in_r : forall (A B : Type) (R : A -> B -> Prop) a b y,
  Forall2 R a b -> In y b -> exists x, In x a /\ R x y.
Proof.
  intros A B R a b y HF. induction HF as [| x y' a b Hxy _ IH]; [contradiction |].
  intros [<- | Hy]; [now exists x; split; [left |] |].
  destruct (IH Hy) as (x' & Hx' & H). exists x'. split; [now right | exact H].
Qed.

Lemma Forall2_map_r : forall (A : Type) (R : A -> A -> Prop) (f : A -> A) l,
  (forall x, In x l -> R x (f x)) -> Forall2 R l (map f l).
Proof.
  intros A R f l H. induction l as [| x l IH]; simpl; constructor.
  - apply H. now left.
  - apply IH. intros y Hy. apply H. now right.
Qed.

Lemma Forall2_flip_sym : forall (A : Type) (R : A -> A -> Prop) a b,
  (forall x y, R x y -> R y x) -> Forall2 R a b -> Forall2 R b a.
Proof.
  intros A R a b Hs HF. induction HF; constructor; auto.
Qed.

Lemma Forall2_trans : forall (A : Type) (R : A -> A -> Prop) a b c,
  (forall x y z, R x y -> R y z -> R x z) ->
  Forall2 R a b -> Forall2 R b c -> Forall2 R a c.
Proof.
  intros A R a b c Ht H1. revert c.
  induction H1 as [| x y a b Hxy _ IH]; intros c H2; inversion H2; subst.
  - constructor.
  - constructor; [exact (Ht _ _ _ Hxy ltac:(eassumption)) | now apply IH].
Qed.

(** Equal images under [f], element by element. *)
Lemma map_eq_Forall2 : forall (A B : Type) (f : A -> B) a l,
  map f a = map f l <-> Forall2 (fun x y => f x = f y) a l.
Proof.
  intros A B f a. induction a as [| x a IH]; intros [| y l]; simpl;
    split; intros H; try discriminate; try constructor.
  - inversion H.
  - inversion H.
  - injection H as H1 H2. exact H1.
  - apply IH. now injection H.
  - inversion H; subst. f_equal; [assumption | now apply IH].
Qed.

(* ================================================================= *)
(** ** Specification facts: reorderings *)

(** The multiset clause of [same_colour], its laws and its decidability. *)

(** Some reordering [l] of [b] matches [a] element by element. *)
Definition reorder_match {A B : Type} (R : A -> B -> Prop) (a : list A) (b : list B)
  : Prop :=
  exists l, Permutation l b /\ Forall2 R a l.

Lemma reorder_match_length : forall (A B : Type) (R : A -> B -> Prop) a b,
  reorder_match R a b -> length a = length b.
Proof.
  intros A B R a b (l & Hp & HF).
  rewrite (Forall2_length HF). exact (Permutation_length Hp).
Qed.

(** [reorder_match] only depends on [R] on the members of the lists. *)
Lemma reorder_match_impl_in : forall (A B : Type) (R R' : A -> B -> Prop) a b,
  (forall x y, In x a -> In y b -> R x y -> R' x y) ->
  reorder_match R a b -> reorder_match R' a b.
Proof.
  intros A B R R' a b H (l & Hp & HF). exists l. split; [exact Hp |].
  apply (Forall2_impl_in _ _ R); [| exact HF].
  intros x y Hx Hy. apply H; [exact Hx |]. exact (Permutation_in _ Hp Hy).
Qed.

Lemma reorder_match_refl : forall (A : Type) (R : A -> A -> Prop) a,
  (forall x, In x a -> R x x) -> reorder_match R a a.
Proof.
  intros A R a H. exists a. split; [reflexivity |].
  induction a as [| x a IH]; constructor.
  - apply H. now left.
  - apply IH. intros y Hy. apply H. now right.
Qed.

Lemma reorder_match_sym : forall (A : Type) (R : A -> A -> Prop) a b,
  (forall x y, R x y -> R y x) -> reorder_match R a b -> reorder_match R b a.
Proof.
  intros A R a b Hs (l & Hp & HF).
  destruct (Permutation_Forall2 Hp (Forall2_flip_sym _ _ _ _ Hs HF))
    as (a' & Ha' & HF').
  exists a'. split; [now symmetry | exact HF'].
Qed.

Lemma reorder_match_trans : forall (A : Type) (R : A -> A -> Prop) a b c,
  (forall x y z, R x y -> R y z -> R x z) ->
  reorder_match R a b -> reorder_match R b c -> reorder_match R a c.
Proof.
  intros A R a b c Ht (l1 & Hp1 & HF1) (l2 & Hp2 & HF2).
  destruct (Permutation_Forall2 (Permutation_sym Hp1) HF2)
    as (l2' & Hp2' & HF2').
  exists l2'. split.
  - exact (Permutation_trans (Permutation_sym Hp2') Hp2).
  - exact (Forall2_trans _ _ _ _ _ Ht HF1 HF2').
Qed.

(** Two mapped lists are reorderings of each other iff the lists are
    reorderings of each other under "equal image". *)
Lemma Permutation_map_reorder_match : forall (A B : Type) (f : A -> B) a b,
  Permutation (map f a) (map f b) <-> reorder_match (fun x y => f x = f y) a b.
Proof.
  intros A B f a b. split.
  - intros Hp. destruct (Permutation_map_inv f b Hp) as (l & Hl & Hbl).
    exists l. split; [now symmetry |]. now apply map_eq_Forall2.
  - intros (l & Hp & HF). apply map_eq_Forall2 in HF. rewrite HF.
    now apply Permutation_map.
Qed.

(** A first element related to [x], with the list split around it. *)
Lemma split_at_related : forall (R : nat -> nat -> Prop),
  (forall x y, {R x y} + {~ R x y}) ->
  forall x b,
  {b1 : list nat & {y : nat & {b2 : list nat | b = b1 ++ y :: b2 /\ R x y}}}
  + {forall y, In y b -> ~ R x y}.
Proof.
  intros R dec x b. induction b as [| z b IH].
  - right. intros y [].
  - destruct (dec x z) as [Hz | Hz].
    + left. exists [], z, b. split; [reflexivity | exact Hz].
    + destruct IH as [(b1 & y & b2 & -> & Hy) | Hn].
      * left. exists (z :: b1), y, b2. split; [reflexivity | exact Hy].
      * right. intros y [<- | Hy]; [exact Hz | now apply Hn].
Qed.

(** For a decidable equivalence on [nat], [reorder_match] is decidable:
    match the first element of [a] to any related element of [b]. *)
Lemma reorder_match_dec : forall (R : nat -> nat -> Prop),
  (forall x y, {R x y} + {~ R x y}) ->
  (forall x y, R x y -> R y x) ->
  (forall x y z, R x y -> R y z -> R x z) ->
  forall a b, {reorder_match R a b} + {~ reorder_match R a b}.
Proof.
  intros R dec Hs Ht a. induction a as [| x a IH]; intros b.
  - destruct b as [| y b].
    + left. exists []. split; constructor.
    + right. intros (l & Hp & HF). inversion HF; subst.
      exact (Permutation_nil_cons Hp).
  - destruct (split_at_related R dec x b) as [(b1 & y & b2 & -> & Hxy) | Hn].
    + destruct (IH (b1 ++ b2)) as [Hr | Hr].
      * left. destruct Hr as (l & Hp & HF). exists (y :: l). split.
        -- exact (Permutation_trans (perm_skip y Hp) (Permutation_middle _ _ _)).
        -- now constructor.
      * right. intros (l & Hp & HF). apply Hr.
        inversion HF as [| x' z a' l' Hxz HF' E1 E2]; subst.
        destruct (Nat.eq_dec z y) as [-> | Hzy].
        -- exists l'. split; [exact (Permutation_cons_app_inv _ _ Hp) | exact HF'].
        -- assert (Hy : In y l').
           { assert (Hy : In y (z :: l')).
             { apply (Permutation_in _ (Permutation_sym Hp)).
               apply in_or_app. right. now left. }
             destruct Hy as [Hy | Hy]; [congruence | exact Hy]. }
           apply in_split in Hy as (l1 & l2 & ->).
           exists (l1 ++ z :: l2). split.
           ++ apply (Permutation_trans (Permutation_sym (Permutation_middle _ _ _))).
              exact (Permutation_app_inv (z :: l1) l2 b1 b2 y Hp).
           ++ apply Forall2_app_inv_r in HF' as (a1 & a2 & H1 & H2 & ->).
              inversion H2 as [| w y' a2' l2' Hwy H2' E1 E2]; subst.
              apply Forall2_app; [exact H1 |]. constructor; [| exact H2'].
              apply (Ht w y z Hwy). exact (Ht y x z (Hs x y Hxy) Hxz).
    + right. intros (l & Hp & HF). inversion HF as [| x' z a' l' Hxz _ E1 E2]; subst.
      apply (Hn z); [| exact Hxz].
      apply (Permutation_in _ Hp). now left.
Qed.

(* ================================================================= *)
(** ** Class counting *)

(** Representatives of classes, for [CRSpec.num_classes] and [stable_at_n]. *)

(** Inputs: [eqb]: boolean relation; [i]: vertex. No [j < i] is
    related to [i]. *)
Definition class_repb (eqb : nat -> nat -> bool) (i : nat) : bool :=
  forallb (fun j => negb (eqb j i)) (seq 0 i).

(** Inputs: [eqb]: boolean relation; [n]: number of vertices. The
    vertices [i < n] that come first in their class. *)
Definition class_reps (eqb : nat -> nat -> bool) (n : nat) : list nat :=
  filter (class_repb eqb) (seq 0 n).

Lemma forallb_ext_in : forall (A : Type) (p q : A -> bool) l,
  (forall x, In x l -> p x = q x) -> forallb p l = forallb q l.
Proof.
  intros A p q l. induction l as [| a t IH]; intros H; simpl.
  - reflexivity.
  - rewrite (H a (or_introl eq_refl)).
    now rewrite (IH (fun x Hx => H x (or_intror Hx))).
Qed.

Lemma NoDup_map_on : forall (A B : Type) (f : A -> B) l,
  NoDup l -> (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup (map f l).
Proof.
  intros A B f l Hnd. induction Hnd as [| x l Hx _ IH]; intros Hinj; simpl;
    constructor.
  - intros Hin. apply in_map_iff in Hin as (y & Hy & Hyl).
    assert (x = y) by (apply Hinj; [now left | now right | auto]).
    subst. contradiction.
  - apply IH. intros a b Ha Hb. apply Hinj; now right.
Qed.

Lemma forallb_false : forall (A : Type) (p : A -> bool) l,
  forallb p l = false -> exists x, In x l /\ p x = false.
Proof.
  intros A p l. induction l as [| x l IH]; simpl; [discriminate |].
  destruct (p x) eqn:E; simpl.
  - intros H. destruct (IH H) as (y & Hy & Hp). exists y. auto.
  - intros _. exists x. auto.
Qed.

Lemma in_class_reps : forall eqb n r,
  In r (class_reps eqb n) <-> r < n /\ forall j, j < r -> eqb j r = false.
Proof.
  intros eqb n r. unfold class_reps, class_repb.
  rewrite filter_In, in_seq, forallb_forall. split.
  - intros [Hr H]. split; [lia |]. intros j Hj.
    specialize (H j ltac:(apply in_seq; lia)). now destruct (eqb j r).
  - intros [Hr H]. split; [lia |]. intros j Hj. apply in_seq in Hj.
    now rewrite (H j ltac:(lia)).
Qed.

Lemma class_reps_NoDup : forall eqb n, NoDup (class_reps eqb n).
Proof. intros eqb n. apply NoDup_filter, seq_NoDup. Qed.

Lemma class_reps_length_le : forall eqb n, length (class_reps eqb n) <= n.
Proof.
  intros eqb n.
  assert (H : incl (class_reps eqb n) (seq 0 n)).
  { intros r Hr. apply in_class_reps in Hr. apply in_seq. lia. }
  pose proof (NoDup_incl_length (class_reps_NoDup eqb n) H) as L.
  now rewrite length_seq in L.
Qed.

(** [class_reps] only depends on [eqb] on the vertices. *)
Lemma class_reps_ext : forall e1 e2 n,
  (forall i j, i < n -> j < n -> e1 i j = e2 i j) -> class_reps e1 n = class_reps e2 n.
Proof.
  intros e1 e2 n H. unfold class_reps. apply filter_ext_in.
  intros i Hi. apply in_seq in Hi. unfold class_repb. apply forallb_ext_in.
  intros j Hj. apply in_seq in Hj. rewrite (H j i); [reflexivity | lia | lia].
Qed.

Section Classes.
  Variable n : nat.
  Variable eqb : nat -> nat -> bool.
  Hypothesis Hrefl : forall i, i < n -> eqb i i = true.
  Hypothesis Hsym : forall i j, i < n -> j < n -> eqb i j = true -> eqb j i = true.
  Hypothesis Htrans : forall i j k, i < n -> j < n -> k < n ->
    eqb i j = true -> eqb j k = true -> eqb i k = true.

  (** Every vertex has a representative in its class. *)
  Lemma class_reps_cover : forall i, i < n ->
    exists r, In r (class_reps eqb n) /\ eqb r i = true.
  Proof.
    intros i. induction i as [i IH] using lt_wf_ind. intros Hi.
    destruct (class_repb eqb i) eqn:E.
    - exists i. split; [| now apply Hrefl].
      unfold class_reps. apply filter_In. split; [apply in_seq; lia | exact E].
    - apply forallb_false in E as (j & Hj & Hji). apply in_seq in Hj.
      apply negb_false_iff in Hji.
      destruct (IH j ltac:(lia) ltac:(lia)) as (r & Hr & Hrj).
      exists r. split; [exact Hr |].
      apply in_class_reps in Hr as [Hr _]. apply (Htrans r j i); auto; lia.
  Qed.

  (** Two representatives of one class are equal. *)
  Lemma class_reps_unique : forall r1 r2,
    In r1 (class_reps eqb n) -> In r2 (class_reps eqb n) -> eqb r1 r2 = true -> r1 = r2.
  Proof.
    intros r1 r2 H1 H2 E.
    apply in_class_reps in H1 as [Hr1 H1], H2 as [Hr2 H2].
    destruct (Nat.lt_trichotomy r1 r2) as [Hlt | [Heq | Hlt]]; [| exact Heq |].
    - rewrite (H2 r1 Hlt) in E. discriminate.
    - pose proof (Hsym r1 r2 Hr1 Hr2 E) as E'.
      rewrite (H1 r2 Hlt) in E'. discriminate.
  Qed.

End Classes.

(** A finer relation has at least the representatives of a coarser one. *)
Lemma class_reps_incl : forall n e e',
  (forall i j, i < n -> j < n -> e' i j = true -> e i j = true) ->
  incl (class_reps e n) (class_reps e' n).
Proof.
  intros n e e' H r Hr. apply in_class_reps in Hr as [Hr Hf].
  apply in_class_reps. split; [exact Hr |]. intros j Hj.
  destruct (e' j r) eqn:E; [| reflexivity].
  pose proof (H j r ltac:(lia) Hr E) as C. rewrite (Hf j Hj) in C.
  discriminate.
Qed.


(** A finer equivalence with no more classes relates the same pairs. *)
Lemma class_reps_same_length : forall n e e',
  (forall i, i < n -> e' i i = true) ->
  (forall i j, i < n -> j < n -> e' i j = true -> e' j i = true) ->
  (forall i j k, i < n -> j < n -> k < n ->
     e' i j = true -> e' j k = true -> e' i k = true) ->
  (forall i j, i < n -> j < n -> e i j = true -> e j i = true) ->
  (forall i j k, i < n -> j < n -> k < n ->
     e i j = true -> e j k = true -> e i k = true) ->
  (forall i j, i < n -> j < n -> e' i j = true -> e i j = true) ->
  length (class_reps e' n) <= length (class_reps e n) ->
  forall i j, i < n -> j < n -> e i j = true -> e' i j = true.
Proof.
  intros n e e' Hr' Hs' Ht' Hs Ht Hfin Hlen i j Hi Hj Hij.
  pose proof (NoDup_length_incl (class_reps_NoDup e n) Hlen (class_reps_incl n e e' Hfin))
    as Hinc.
  destruct (class_reps_cover n e' Hr' Ht' i Hi) as (ri & Hri & Ei).
  destruct (class_reps_cover n e' Hr' Ht' j Hj) as (rj & Hrj & Ej).
  pose proof Hri as Hri'. pose proof Hrj as Hrj'.
  apply in_class_reps in Hri' as [Hri_n _], Hrj' as [Hrj_n _].
  assert (Er : ri = rj).
  { apply (class_reps_unique n e Hs); [now apply Hinc | now apply Hinc |].
    apply (Ht ri i rj Hri_n Hi Hrj_n (Hfin _ _ Hri_n Hi Ei)).
    apply (Ht i j rj Hi Hj Hrj_n Hij).
    apply (Hs rj j Hrj_n Hj (Hfin _ _ Hrj_n Hj Ej)). }
  subst rj. apply (Ht' i ri j Hi Hri_n Hj); [| exact Ej].
  exact (Hs' ri i Hri_n Hi Ei).
Qed.

(** If [f] takes the values [0 .. K-1] on the vertices and no
    others, there are [K] classes of equal values. *)
Lemma class_reps_values_length : forall n (f : nat -> nat) K,
  (forall v, v < n -> f v < K) ->
  (forall x, x < K -> exists v, v < n /\ f v = x) ->
  length (class_reps (fun i j => f i =? f j) n) = K.
Proof.
  intros n f K Hlt Hon.
  set (e := fun i j => f i =? f j).
  set (F := class_reps e n).
  assert (Hs : forall i j, i < n -> j < n -> e i j = true -> e j i = true).
  { unfold e. intros i j _ _ H. apply Nat.eqb_eq in H.
    apply Nat.eqb_eq. congruence. }
  assert (Hnd : NoDup (map f F)).
  { apply NoDup_map_on; [apply class_reps_NoDup |].
    intros x y Hx Hy E. apply (class_reps_unique n e Hs x y Hx Hy).
    unfold e. now apply Nat.eqb_eq. }
  assert (H1 : incl (map f F) (seq 0 K)).
  { intros x Hx. apply in_map_iff in Hx as (r & <- & Hr).
    apply in_class_reps in Hr as [Hr _]. apply in_seq. specialize (Hlt r Hr). lia. }
  assert (H2 : incl (seq 0 K) (map f F)).
  { intros x Hx. apply in_seq in Hx.
    destruct (Hon x ltac:(lia)) as (v & Hv & <-).
    destruct (class_reps_cover n e ltac:(intros; apply Nat.eqb_refl)
                ltac:(intros i j k _ _ _ E1 E2; unfold e in *;
                      apply Nat.eqb_eq in E1, E2; apply Nat.eqb_eq; congruence)
                v Hv) as (r & Hr & E).
    apply Nat.eqb_eq in E. rewrite <- E. now apply in_map. }
  pose proof (NoDup_incl_length Hnd H1) as L1.
  pose proof (NoDup_incl_length (seq_NoDup K 0) H2) as L2.
  rewrite length_map, length_seq in *. lia.
Qed.

(* ================================================================= *)
(** ** Algorithm steps *)

(** Sorted lists, filters and tabulated lists, for [CRAlgorithmProof]. *)

Lemma le_transitive : Relations_1.Transitive le.
Proof. intros x y z; lia. Qed.

(** Sorted lists that are reorderings of each other are equal. *)
Lemma sorted_perm_eq : forall l1 l2,
  Sorted le l1 -> Sorted le l2 -> Permutation l1 l2 -> l1 = l2.
Proof.
  intros l1 l2 H1 H2.
  apply (Sorted_StronglySorted le_transitive) in H1, H2.
  revert l2 H2. induction H1 as [| a t _ IH Ha]; intros l2 H2 Hp.
  - symmetry. now apply Permutation_nil.
  - destruct l2 as [| b u].
    + exfalso. exact (Permutation_nil_cons (Permutation_sym Hp)).
    + inversion H2 as [| b' u' Hu Hb]; subst.
      rewrite Forall_forall in Ha, Hb.
      assert (Hab : a = b).
      { assert (HaIn : In a (b :: u)) by (apply (Permutation_in _ Hp); now left).
        assert (HbIn : In b (a :: t))
          by (apply (Permutation_in _ (Permutation_sym Hp)); now left).
        destruct HaIn as [-> | HaIn]; [reflexivity |].
        destruct HbIn as [-> | HbIn]; [reflexivity |].
        specialize (Ha b HbIn). specialize (Hb a HaIn). lia. }
      subst. f_equal. apply IH; [exact Hu |].
      exact (Permutation_cons_inv Hp).
Qed.

Lemma StronglySorted_lt_NoDup : forall l, StronglySorted lt l -> NoDup l.
Proof.
  intros l H. induction H as [| a l _ IH Ha]; constructor; [| exact IH].
  intros Hin. rewrite Forall_forall in Ha. specialize (Ha a Hin). lia.
Qed.

Lemma StronglySorted_lt_le : forall l, StronglySorted lt l -> Sorted le l.
Proof.
  intros l H. apply StronglySorted_Sorted.
  induction H as [| a l _ IH Ha]; constructor; [exact IH |].
  rewrite Forall_forall in *. intros x Hx. specialize (Ha x Hx). lia.
Qed.

(** Strictly increasing lists with the same members are equal. *)
Lemma StronglySorted_lt_eq : forall l1 l2,
  StronglySorted lt l1 -> StronglySorted lt l2 ->
  (forall x, In x l1 <-> In x l2) -> l1 = l2.
Proof.
  intros l1 l2 H1 H2 H. apply sorted_perm_eq.
  - now apply StronglySorted_lt_le.
  - now apply StronglySorted_lt_le.
  - apply NoDup_Permutation; [now apply StronglySorted_lt_NoDup
                             | now apply StronglySorted_lt_NoDup | exact H].
Qed.

Lemma StronglySorted_filter : forall (A : Type) (R : A -> A -> Prop) f l,
  StronglySorted R l -> StronglySorted R (filter f l).
Proof.
  intros A R f l H. induction H as [| a l _ IH Ha]; simpl; [constructor |].
  destruct (f a); [| exact IH]. constructor; [exact IH |].
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx. now apply Ha.
Qed.

Lemma Sorted_impl : forall (A : Type) (R R' : A -> A -> Prop) l,
  (forall x y, R x y -> R' x y) -> Sorted R l -> Sorted R' l.
Proof.
  intros A R R' l H HS. induction HS as [| a l _ IH Hd]; constructor; [exact IH |].
  destruct Hd; constructor. now apply H.
Qed.

Lemma StronglySorted_impl : forall (A : Type) (R R' : A -> A -> Prop) l,
  (forall x y, R x y -> R' x y) -> StronglySorted R l -> StronglySorted R' l.
Proof.
  intros A R R' l H HS. induction HS as [| a l _ IH Ha]; constructor; [exact IH |].
  rewrite Forall_forall in *. intros x Hx. apply H, Ha, Hx.
Qed.

Lemma StronglySorted_map : forall (A B : Type) (R : B -> B -> Prop) (f : A -> B) l,
  StronglySorted (fun x y => R (f x) (f y)) l -> StronglySorted R (map f l).
Proof.
  intros A B R f l HS. induction HS as [| a l _ IH Ha]; simpl; constructor; [exact IH |].
  rewrite Forall_forall in *. intros y Hy. apply in_map_iff in Hy as (x & <- & Hx).
  now apply Ha.
Qed.

Lemma StronglySorted_lt_seq : forall s n, StronglySorted lt (seq s n).
Proof.
  intros s n. revert s. induction n as [| n IH]; intros s; simpl; constructor.
  - apply IH.
  - apply Forall_forall. intros x Hx. apply in_seq in Hx. lia.
Qed.

(** Entry [v] of a list tabulated over [0 .. n-1]. *)
Lemma nth_map_seq : forall (A : Type) (F : nat -> A) n v d,
  v < n -> nth v (map F (seq 0 n)) d = F v.
Proof.
  intros A F n v d Hv.
  rewrite (nth_indep _ d (F 0)) by (now rewrite length_map, length_seq).
  rewrite map_nth, seq_nth by exact Hv. reflexivity.
Qed.

Lemma filter_none : forall (A : Type) (f : A -> bool) l,
  (forall x, In x l -> f x = false) -> filter f l = [].
Proof.
  intros A f l H. induction l as [| x l IH]; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)). apply IH. intros y Hy. apply H. now right.
Qed.

Lemma filter_all : forall (A : Type) (f : A -> bool) l,
  (forall x, In x l -> f x = true) -> filter f l = l.
Proof.
  intros A f l H. induction l as [| x l IH]; simpl; [reflexivity |].
  rewrite (H x (or_introl eq_refl)). f_equal. apply IH. intros y Hy. apply H. now right.
Qed.

(** Filtering twice, where the second test implies the first. *)
Lemma filter_filter_sub : forall (A : Type) (f g : A -> bool) l,
  (forall x, f x = true -> g x = true) -> filter f (filter g l) = filter f l.
Proof.
  intros A f g l H. induction l as [| x l IH]; simpl; [reflexivity |].
  destruct (g x) eqn:Eg; simpl.
  - destruct (f x); [f_equal |]; exact IH.
  - destruct (f x) eqn:Ef; [| exact IH]. rewrite (H x Ef) in Eg. discriminate.
Qed.
