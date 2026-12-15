(** * Automorphism

    Structural automorphic equivalence (thesis Ch. 5): two vertices
    are equivalent if some automorphism of the graph maps one to the
    other. Attributes are ignored. Nothing here refers to colour refinement.

    Part A holds the trusted definitions [is_automorphism] and
    [Aut]. Part B is proved: [Aut] is an equivalence on
    the vertices ([Aut_equiv]), an automorphism maps the neighbours of [i] onto the
    neighbours of [phi i], and a triangle helper (untrusted) used by
    the examples. *)

From Stdlib Require Import Arith Bool List Lia Permutation.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity.
From IFGraphData.StructuralNotions Require Import Structural.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(** Inputs: [g]: graph; [phi]: map on vertices. [phi] is an
    automorphism of [g]: a bijection of the vertices [0 .. n-1] that
    preserves adjacency. Attributes are ignored. Values outside the
    range don't matter. *)
Definition is_automorphism (g : graph) (phi : nat -> nat) : Prop :=
  let n := num_vertices g in
  (forall i, i < n -> phi i < n) /\
  (forall i j, i < n -> j < n -> phi i = phi j -> i = j) /\
  (forall j, j < n -> exists i, i < n /\ phi i = j) /\
  (forall i j, i < n -> j < n -> adj g (phi i) (phi j) = adj g i j).

(** Inputs: [g]: graph; [i], [j]: vertices (via [rel]). Structural
    automorphic equivalence: some automorphism maps [i] to [j]. *)
Definition Aut (g : graph) : rel :=
  fun i j => exists phi, is_automorphism g phi /\ phi i = j.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** [Aut] is an equivalence on the vertices *)

Lemma id_automorphism : forall g, is_automorphism g (fun i => i).
Proof.
  intros g. repeat split; auto. intros j Hj. now exists j.
Qed.

Lemma compose_automorphism : forall g phi psi,
  is_automorphism g phi -> is_automorphism g psi ->
  is_automorphism g (fun i => psi (phi i)).
Proof.
  intros g phi psi (Hr1 & Hi1 & Hs1 & Ha1) (Hr2 & Hi2 & Hs2 & Ha2).
  repeat split.
  - intros i Hi. auto.
  - intros i j Hi Hj E. apply Hi1; [exact Hi | exact Hj | apply Hi2; auto].
  - intros j Hj. destruct (Hs2 j Hj) as (m & Hm & <-).
    destruct (Hs1 m Hm) as (i & Hi & <-). now exists i.
  - intros i j Hi Hj. rewrite Ha2 by auto. now apply Ha1.
Qed.

(** The inverse, as a computable search over [seq 0 n]. *)
Definition inv_aut (g : graph) (phi : nat -> nat) (j : nat) : nat :=
  match find (fun i => phi i =? j) (seq 0 (num_vertices g)) with
  | Some i => i
  | None => 0
  end.

Lemma inv_aut_spec : forall g phi j,
  is_automorphism g phi -> j < num_vertices g ->
  inv_aut g phi j < num_vertices g /\ phi (inv_aut g phi j) = j.
Proof.
  intros g phi j (_ & _ & Hs & _) Hj. unfold inv_aut.
  destruct (find (fun i => phi i =? j) (seq 0 (num_vertices g))) as [i |] eqn:E.
  - apply find_some in E as [Hin Heq]. apply in_seq in Hin.
    apply Nat.eqb_eq in Heq. split; [lia | exact Heq].
  - exfalso. destruct (Hs j Hj) as (i & Hi & Hphi).
    assert (Hin : In i (seq 0 (num_vertices g))) by (apply in_seq; lia).
    pose proof (find_none _ _ E i Hin) as H. simpl in H.
    rewrite Hphi, Nat.eqb_refl in H. discriminate.
Qed.

Lemma inv_aut_left : forall g phi i,
  is_automorphism g phi -> i < num_vertices g ->
  inv_aut g phi (phi i) = i.
Proof.
  intros g phi i Haut Hi. pose proof Haut as (Hr & Hinj & _).
  destruct (inv_aut_spec g phi (phi i) Haut (Hr i Hi)) as [H1 H2].
  apply Hinj; auto.
Qed.

Lemma inv_automorphism : forall g phi,
  is_automorphism g phi -> is_automorphism g (inv_aut g phi).
Proof.
  intros g phi Haut. pose proof Haut as (Hr & Hinj & Hs & Ha).
  repeat split.
  - intros j Hj. now apply inv_aut_spec.
  - intros a b Ha' Hb E.
    destruct (inv_aut_spec g phi a Haut Ha') as [_ Ea].
    destruct (inv_aut_spec g phi b Haut Hb) as [_ Eb].
    rewrite <- Ea, <- Eb, E. reflexivity.
  - intros i Hi. exists (phi i). split; [now apply Hr |].
    now apply inv_aut_left.
  - intros a b Ha' Hb.
    destruct (inv_aut_spec g phi a Haut Ha') as [La Ea].
    destruct (inv_aut_spec g phi b Haut Hb) as [Lb Eb].
    rewrite <- (Ha _ _ La Lb), Ea, Eb. reflexivity.
Qed.

(** The image of a vertex is a vertex. *)
Lemma Aut_bounded : forall g i j,
  i < num_vertices g -> Aut g i j -> j < num_vertices g.
Proof.
  intros g i j Hi (phi & (Hr & _) & <-). auto.
Qed.

Theorem Aut_refl : forall g, refl_on (num_vertices g) (Aut g).
Proof.
  intros g i _.
  exists (fun i => i). split; [apply id_automorphism | reflexivity].
Qed.

Theorem Aut_sym : forall g, sym_on (num_vertices g) (Aut g).
Proof.
  intros g i j Hi _ (phi & Haut & <-).
  exists (inv_aut g phi). split; [now apply inv_automorphism |].
  now apply inv_aut_left.
Qed.

Theorem Aut_trans : forall g, trans_on (num_vertices g) (Aut g).
Proof.
  intros g i j l _ _ _ (phi & H1 & <-) (psi & H2 & <-).
  exists (fun x => psi (phi x)).
  split; [now apply compose_automorphism | reflexivity].
Qed.

(** [Aut g] is an equivalence relation on the vertices. *)
Theorem Aut_equiv : forall g, equiv_on (num_vertices g) (Aut g).
Proof.
  intros g. split; [apply Aut_refl | split; [apply Aut_sym | apply Aut_trans]].
Qed.

(* ================================================================= *)
(** ** Neighbours *)

(** A map that is injective on the members of a list keeps it
    duplicate-free. *)
Lemma NoDup_map_inj_on : forall (f : nat -> nat) l,
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros f l Hinj Hnd. induction Hnd as [| x l Hx Hnd IH]; simpl.
  - constructor.
  - constructor.
    + intros Hin. apply in_map_iff in Hin as (y & Hy & Hyl).
      assert (y = x) by (apply Hinj; simpl; auto). subst. contradiction.
    + apply IH. intros a b Ha Hb. apply Hinj; simpl; auto.
Qed.

(** An automorphism maps the neighbours of [i] onto the neighbours of
    [phi i]. *)
Theorem aut_neighbours : forall g phi i,
  is_automorphism g phi -> i < num_vertices g ->
  Permutation (neighbours g (phi i)) (map phi (neighbours g i)).
Proof.
  intros g phi i Haut Hi. pose proof Haut as (Hr & Hinj & Hs & Ha).
  apply NoDup_Permutation.
  - apply neighbours_NoDup.
  - apply NoDup_map_inj_on; [| apply neighbours_NoDup].
    intros x y Hx Hy. apply in_neighbours_iff in Hx, Hy.
    apply Hinj; tauto.
  - intros x. rewrite in_neighbours_iff, in_map_iff. split.
    + intros [Hx Hadj]. destruct (Hs x Hx) as (y & Hy & <-).
      exists y. split; [reflexivity |]. apply in_neighbours_iff.
      split; [exact Hy |]. now rewrite <- (Ha i y Hi Hy).
    + intros (y & <- & Hin). apply in_neighbours_iff in Hin as [Hy Hadj].
      split; [now apply Hr |]. now rewrite (Ha i y Hi Hy).
Qed.

(* ================================================================= *)
(** ** Triangles (untrusted helper for the examples) *)

(** [u] lies on a triangle. *)
Definition in_triangle (g : graph) (u : nat) : Prop :=
  exists a b, a < num_vertices g /\ b < num_vertices g /\
    adj g u a = true /\ adj g a b = true /\ adj g b u = true.

Definition in_triangleb (g : graph) (u : nat) : bool :=
  let vs := seq 0 (num_vertices g) in
  existsb (fun a => existsb (fun b => adj g u a && adj g a b && adj g b u) vs) vs.

Lemma in_triangleb_iff : forall g u, in_triangleb g u = true <-> in_triangle g u.
Proof.
  intros g u. unfold in_triangleb, in_triangle. rewrite existsb_exists. split.
  - intros (a & Ha & H). apply existsb_exists in H as (b & Hb & H).
    apply in_seq in Ha, Hb. rewrite !andb_true_iff in H.
    exists a, b. repeat split; try lia; tauto.
  - intros (a & b & Ha & Hb & H1 & H2 & H3). exists a.
    split; [apply in_seq; lia |]. apply existsb_exists. exists b.
    split; [apply in_seq; lia |]. now rewrite H1, H2, H3.
Qed.

Lemma in_triangleb_spec : forall g u, reflect (in_triangle g u) (in_triangleb g u).
Proof. intros g u. apply iff_reflect. symmetry. apply in_triangleb_iff. Qed.

Lemma aut_in_triangle : forall g phi u,
  is_automorphism g phi -> u < num_vertices g ->
  in_triangle g u -> in_triangle g (phi u).
Proof.
  intros g phi u (Hr & _ & _ & Ha) Hu (a & b & Ha' & Hb & H1 & H2 & H3).
  exists (phi a), (phi b). repeat split; auto; now rewrite Ha.
Qed.

(** Automorphic vertices are both on a triangle or both not. *)
Theorem Aut_in_triangle : forall g i j,
  i < num_vertices g -> Aut g i j -> (in_triangle g i <-> in_triangle g j).
Proof.
  intros g i j Hi H. pose proof (Aut_bounded g i j Hi H) as Hj.
  pose proof (Aut_sym g i j Hi Hj H) as H'.
  destruct H as (phi & Haut & <-).
  destruct H' as (psi & Haut' & Epsi).
  split; intros Ht.
  - now apply aut_in_triangle.
  - rewrite <- Epsi. now apply aut_in_triangle.
Qed.
