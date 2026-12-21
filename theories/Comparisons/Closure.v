(** * Closure

    Implications between fairness notions in general. Fairness for a
    relation is fairness for its equivalence closure; fairness for one
    decidable relation implies fairness for another, for every
    labelling, iff the second lies inside the closure of the first,
    and a pair outside the closure separates the two; some label for a
    new vertex keeps a dataset fair iff it is fair without it and the
    old vertices related to the new one carry one label.

    Part A holds the trusted definitions that the statements of this
    file use and that no earlier file defines:
    - relations: [eq_closure], [rel_dec];
    - adding a vertex: [add_vertex].
    Part B is proved.

    Names of relations: two general relations are [R] and [R']. *)

From Stdlib Require Import Arith Bool List Lia.
Import ListNotations.
From IFGraphData.Core Require Import Graph Similarity Fairness.

(* ================================================================= *)
(* ================================================================= *)
(** * Part A: trusted definitions *)

(* ================================================================= *)
(** ** Relations *)

(** Inputs: [n]: number of vertices; [R]: relation. The equivalence
    closure of [R] on the vertices: the smallest equivalence on
    [i, j < n] that contains [R] there. Two vertices are related iff
    a chain of [R]-pairs, each read in either direction, joins them. *)
Inductive eq_closure (n : nat) (R : rel) : rel :=
| ec_base  : forall i j, i < n -> j < n -> R i j -> eq_closure n R i j
| ec_refl  : forall i, i < n -> eq_closure n R i i
| ec_sym   : forall i j, eq_closure n R i j -> eq_closure n R j i
| ec_trans : forall i j k,
    eq_closure n R i j -> eq_closure n R j k -> eq_closure n R i k.

(** Inputs: [n]: number of vertices; [R]: relation. [R] is decidable
    on the vertices: some boolean test agrees with it on [i, j < n].
    Used as a hypothesis only. *)
Definition rel_dec (n : nat) (R : rel) : Prop :=
  exists Rb : nat -> nat -> bool,
    forall i j, i < n -> j < n -> (Rb i j = true <-> R i j).

(* ================================================================= *)
(** ** Adding a vertex *)

(** Inputs: [D]: dataset; [x]: attribute vector of the new vertex;
    [l]: its label; [nbrs]: the old vertices it is joined to. The new
    vertex gets the number [n] (the old number of vertices). *)
Definition add_vertex (D : dataset) (x : list nat) (l : nat) (nbrs : list nat) : dataset :=
  let g := ds_graph D in
  {| ds_graph := {| dim := dim g; vertex_attrs := vertex_attrs g ++ [x];
                    edges := edges g ++ map (fun u => (num_vertices g, u)) nbrs |};
     ds_labels := ds_labels D ++ [l] |}.

(* ================================================================= *)
(* ================================================================= *)
(** * Part B: proved (nothing below is trusted) *)

(* ================================================================= *)
(** ** The equivalence closure *)

Lemma eq_closure_bounded : forall n R i j,
  eq_closure n R i j -> i < n /\ j < n.
Proof. intros n R i j H. induction H; tauto. Qed.

Lemma eq_closure_equiv_on : forall n R, equiv_on n (eq_closure n R).
Proof.
  intros n R. repeat split.
  - intros i Hi. now apply ec_refl.
  - intros i j _ _ H. now apply ec_sym.
  - intros i j k _ _ _ H1 H2. now apply (ec_trans _ _ i j k).
Qed.

(** A larger relation on the vertices has a larger closure. *)
Lemma eq_closure_mono : forall n R R',
  sub_on n R R' -> forall i j, eq_closure n R i j -> eq_closure n R' i j.
Proof.
  intros n R R' Hsub i j H. induction H.
  - apply ec_base; auto.
  - now apply ec_refl.
  - now apply ec_sym.
  - now apply (ec_trans _ _ i j k).
Qed.

Lemma eq_closure_ext : forall n R R',
  (forall i j, i < n -> j < n -> (R i j <-> R' i j)) ->
  forall i j, eq_closure n R i j <-> eq_closure n R' i j.
Proof.
  intros n R R' H i j. split; apply eq_closure_mono;
    intros a b Ha Hb; apply H; auto.
Qed.

(** Fairness for [R] is fairness for its equivalence closure. *)
Theorem fair_eq_closure : forall n l R,
  fair n l R <-> fair n l (eq_closure n R).
Proof.
  intros n l R. split.
  - intros Hf i j _ _ H. induction H as [| | | i j k _ IH1 _ IH2]; auto.
    congruence.
  - intros Hf i j Hi Hj H. apply Hf; auto. now apply ec_base.
Qed.

(* ================================================================= *)
(** ** Deciding the closure

    For a decidable relation the closure is decidable: a class number
    per vertex, computed by merging the classes of every related pair
    in turn (no efficiency intended; used only inside proofs). *)

(** Merge the class of [snd p] into the class of [fst p]. *)
Definition merge (c : nat -> nat) (p : nat * nat) : nat -> nat :=
  fun w => if c w =? c (snd p) then c (fst p) else c w.

Fixpoint merge_all (c : nat -> nat) (P : list (nat * nat)) : nat -> nat :=
  match P with
  | [] => c
  | p :: P' => merge_all (merge c p) P'
  end.

(** The pairs of vertices the test relates. *)
Definition rel_pairs (n : nat) (Rb : nat -> nat -> bool) : list (nat * nat) :=
  filter (fun p => Rb (fst p) (snd p)) (list_prod (seq 0 n) (seq 0 n)).

(** One class number per vertex. *)
Definition closure_class (n : nat) (Rb : nat -> nat -> bool) : nat -> nat :=
  merge_all (fun v => v) (rel_pairs n Rb).

Lemma eq_closure_empty : forall n x y, x < n -> y < n ->
  (x = y <-> eq_closure n (fun _ _ => False) x y).
Proof.
  intros n x y Hx Hy. split; [intros <-; now apply ec_refl |].
  intros H. clear Hx Hy. induction H; [contradiction | reflexivity | congruence | congruence].
Qed.

(** Adding one pair [(u, v)] to a relation. *)
Lemma eq_closure_add : forall n Q u v x y,
  u < n -> v < n ->
  let E := eq_closure n Q in
  (eq_closure n (fun a b => Q a b \/ (a, b) = (u, v)) x y <->
   E x y \/ (E x u /\ E v y) \/ (E x v /\ E u y)).
Proof.
  intros n Q u v x y Hu Hv E. subst E. split.
  - intros H. induction H as [i j Hi Hj [HQ | Huv] | i Hi | i j _ IH
                             | i j k _ IH1 _ IH2].
    + left. now apply ec_base.
    + injection Huv as -> ->. right. left. split; now apply ec_refl.
    + left. now apply ec_refl.
    + destruct IH as [H | [[H1 H2] | [H1 H2]]].
      * left. now apply ec_sym.
      * right. right. split; now apply ec_sym.
      * right. left. split; now apply ec_sym.
    + destruct IH1 as [A | [[A1 A2] | [A1 A2]]], IH2 as [B | [[B1 B2] | [B1 B2]]];
        first [ left; solve [eauto using ec_trans, ec_sym]
              | right; left; split; solve [eauto using ec_trans, ec_sym]
              | right; right; split; solve [eauto using ec_trans, ec_sym] ].
  - assert (Hsub : forall a b, eq_closure n Q a b ->
                     eq_closure n (fun a b => Q a b \/ (a, b) = (u, v)) a b)
      by (apply eq_closure_mono; intros a b _ _ H; now left).
    assert (Huv : eq_closure n (fun a b => Q a b \/ (a, b) = (u, v)) u v)
      by (apply ec_base; auto).
    intros [H | [[H1 H2] | [H1 H2]]].
    + now apply Hsub.
    + apply (ec_trans _ _ x u y); [now apply Hsub |].
      apply (ec_trans _ _ u v y); [exact Huv | now apply Hsub].
    + apply (ec_trans _ _ x v y); [now apply Hsub |].
      apply (ec_trans _ _ v u y); [now apply ec_sym | now apply Hsub].
Qed.

Lemma merge_spec : forall n (E : rel) c u v,
  u < n -> v < n ->
  (forall x y, x < n -> y < n -> (c x = c y <-> E x y)) ->
  forall x y, x < n -> y < n ->
  (merge c (u, v) x = merge c (u, v) y <->
   E x y \/ (E x u /\ E v y) \/ (E x v /\ E u y)).
Proof.
  intros n E c u v Hu Hv Hc x y Hx Hy.
  rewrite <- (Hc x y Hx Hy), <- (Hc x u Hx Hu), <- (Hc v y Hv Hy),
          <- (Hc x v Hx Hv), <- (Hc u y Hu Hy).
  unfold merge. simpl.
  destruct (Nat.eqb_spec (c x) (c v)), (Nat.eqb_spec (c y) (c v));
    split; intros; intuition congruence.
Qed.

Lemma merge_all_spec : forall n P (Q : rel) c,
  (forall p, In p P -> fst p < n /\ snd p < n) ->
  (forall x y, x < n -> y < n -> (c x = c y <-> eq_closure n Q x y)) ->
  forall x y, x < n -> y < n ->
  (merge_all c P x = merge_all c P y <->
   eq_closure n (fun a b => Q a b \/ In (a, b) P) x y).
Proof.
  intros n P. induction P as [| [u v] P IH]; intros Q c HP Hc x y Hx Hy; simpl.
  - rewrite (Hc x y Hx Hy). apply eq_closure_ext. intros. tauto.
  - destruct (HP (u, v) (or_introl eq_refl)) as [Hu Hv]. simpl in Hu, Hv.
    rewrite (IH (fun a b => Q a b \/ (a, b) = (u, v)) (merge c (u, v))).
    + apply eq_closure_ext. intros a b _ _. split; intros H; intuition congruence.
    + intros p Hp. apply HP. now right.
    + intros a b Ha Hb. rewrite eq_closure_add by assumption.
      now apply (merge_spec n (eq_closure n Q)).
    + exact Hx.
    + exact Hy.
Qed.

(** The class numbers decide the closure. *)
Lemma closure_class_spec : forall n (R : rel) Rb,
  (forall i j, i < n -> j < n -> (Rb i j = true <-> R i j)) ->
  forall i j, i < n -> j < n ->
  (closure_class n Rb i = closure_class n Rb j <-> eq_closure n R i j).
Proof.
  intros n R Rb HRb i j Hi Hj. unfold closure_class.
  rewrite (merge_all_spec n (rel_pairs n Rb) (fun _ _ => False)).
  - apply eq_closure_ext. intros a b Ha Hb.
    unfold rel_pairs. rewrite filter_In, in_prod_iff, !in_seq. simpl.
    rewrite <- (HRb a b Ha Hb). split; [tauto |]. intros H. right. repeat split; auto; lia.
  - intros p Hp. unfold rel_pairs in Hp. apply filter_In in Hp as [Hp _].
    destruct p as [a b]. apply in_prod_iff in Hp as [Ha Hb].
    apply in_seq in Ha, Hb. simpl. lia.
  - intros x y Hx Hy. now apply eq_closure_empty.
  - exact Hi.
  - exact Hj.
Qed.

(* ================================================================= *)
(** ** Implications between fairness notions *)

(** Fairness for [R] implies fairness for [R'], for every
    labelling, iff [R'] lies inside the closure of [R]. *)
Theorem fair_implies_iff_sub_closure : forall n R R',
  rel_dec n R ->
  ((forall l, fair n l R -> fair n l R') <-> sub_on n R' (eq_closure n R)).
Proof.
  intros n R R' [Rb HRb]. split.
  - intros H i j Hi Hj HR'.
    assert (Hfair : fair n (closure_class n Rb) R).
    { intros a b Ha Hb HR. apply (closure_class_spec n R Rb HRb a b Ha Hb).
      now apply ec_base. }
    apply (closure_class_spec n R Rb HRb i j Hi Hj).
    exact (H _ Hfair i j Hi Hj HR').
  - intros Hsub l Hf. apply (fair_antitone _ _ _ _ Hsub).
    exact (proj1 (fair_eq_closure n l R) Hf).
Qed.

(** A pair outside the closure separates the two notions. *)
Corollary fair_separation : forall n R R' i j,
  rel_dec n R -> i < n -> j < n -> R' i j -> ~ eq_closure n R i j ->
  exists l, fair n l R /\ ~ fair n l R'.
Proof.
  intros n R R' i j [Rb HRb] Hi Hj HR' Hnot.
  exists (closure_class n Rb). split.
  - intros a b Ha Hb HR. apply (closure_class_spec n R Rb HRb a b Ha Hb).
    now apply ec_base.
  - intros Hf. apply Hnot. apply (closure_class_spec n R Rb HRb i j Hi Hj).
    exact (Hf i j Hi Hj HR').
Qed.

Lemma rel_dec_within : forall n d eps, rel_dec n (within d eps).
Proof.
  intros n d eps. exists (fun i j => d i j <=? eps).
  intros i j _ _. unfold within. apply Nat.leb_le.
Qed.

(* ================================================================= *)
(** ** Labelling a new vertex

    The old vertices are [0 .. n-1], the new vertex is [n]. A relation
    on [S n] vertices restricts to the old ones by reading it there. *)

(** The labelling-level form: [l] on the old vertices, [lv] on the
    new one. *)
Lemma fair_extend_iff : forall n l R,
  rel_dec (S n) R ->
  (exists lv, fair (S n) (fun v => if v =? n then lv else l v) R) <->
  fair n l R /\
  (forall i j, i < n -> j < n -> (R i n \/ R n i) -> (R j n \/ R n j) -> l i = l j).
Proof.
  intros n l R [Rb HRb].
  assert (Hold : forall v, v < n -> (v =? n) = false) by (intros v Hv; apply Nat.eqb_neq; lia).
  split.
  - intros (lv & Hf).
    assert (Hn : forall i, i < n -> (R i n \/ R n i) -> l i = lv).
    { intros i Hi [H | H].
      - specialize (Hf i n ltac:(lia) ltac:(lia) H). cbv beta in Hf.
        now rewrite Nat.eqb_refl, (Hold i Hi) in Hf.
      - specialize (Hf n i ltac:(lia) ltac:(lia) H). cbv beta in Hf.
        now rewrite Nat.eqb_refl, (Hold i Hi) in Hf. }
    split.
    + intros i j Hi Hj H. specialize (Hf i j ltac:(lia) ltac:(lia) H). cbv beta in Hf.
      now rewrite !Hold in Hf.
    + intros i j Hi Hj Hin Hjn. now rewrite (Hn i Hi Hin), (Hn j Hj Hjn).
  - intros [Hf Hsame].
    set (near := fun i => Rb i n || Rb n i).
    assert (Hnear : forall i, i < n -> (near i = true <-> R i n \/ R n i)).
    { intros i Hi. unfold near. rewrite orb_true_iff, !HRb by lia. reflexivity. }
    set (lv := match find near (seq 0 n) with Some i => l i | None => 0 end).
    assert (Hlv : forall i, i < n -> (R i n \/ R n i) -> l i = lv).
    { intros i Hi Hin. unfold lv. destruct (find near (seq 0 n)) as [i0 |] eqn:E.
      - apply find_some in E as [Hi0 E]. apply in_seq in Hi0.
        apply Hsame; [exact Hi | lia | exact Hin |]. apply Hnear; [lia | exact E].
      - exfalso. assert (Hf' : near i = false) by (apply (find_none _ _ E); apply in_seq; lia).
        apply Hnear in Hin; [congruence | exact Hi]. }
    exists lv. intros a b Ha Hb H.
    destruct (Nat.eqb_spec a n), (Nat.eqb_spec b n); subst.
    + reflexivity.
    + symmetry. apply Hlv; [lia | now right].
    + apply Hlv; [lia | now left].
    + apply Hf; [lia | lia | exact H].
Qed.

Lemma num_vertices_add_vertex : forall D x lv nbrs,
  num_vertices (ds_graph (add_vertex D x lv nbrs)) = S (num_vertices (ds_graph D)).
Proof.
  intros D x lv nbrs. unfold num_vertices. simpl. rewrite length_app. simpl. lia.
Qed.

Lemma label_add_vertex : forall D x lv nbrs v,
  wf_dataset D -> v < S (num_vertices (ds_graph D)) ->
  label (add_vertex D x lv nbrs) v =
  if v =? num_vertices (ds_graph D) then lv else label D v.
Proof.
  intros D x lv nbrs v [_ Hl] Hv. unfold label. simpl.
  destruct (Nat.eqb_spec v (num_vertices (ds_graph D))) as [-> | Hne].
  - rewrite app_nth2 by lia. now rewrite Hl, Nat.sub_diag.
  - apply app_nth1. lia.
Qed.

(** Some label for the new vertex keeps the dataset fair iff it is
    fair without it and all old vertices related to the new one, in
    either direction, carry one label. *)
Theorem fair_add_vertex_iff : forall D x nbrs R,
  wf_dataset D ->
  rel_dec (S (num_vertices (ds_graph D))) R ->
  let n := num_vertices (ds_graph D) in
  (exists lv, fair_ds (add_vertex D x lv nbrs) R) <->
  fair_ds D R /\
  (forall i j, i < n -> j < n -> (R i n \/ R n i) -> (R j n \/ R n j) ->
     label D i = label D j).
Proof.
  intros D x nbrs R Hwf Hdec. cbv zeta. unfold fair_ds at 2.
  rewrite <- (fair_extend_iff _ (label D) R Hdec).
  assert (E : forall lv, fair_ds (add_vertex D x lv nbrs) R <->
    fair (S (num_vertices (ds_graph D)))
      (fun v => if v =? num_vertices (ds_graph D) then lv else label D v) R).
  { intros lv. unfold fair_ds. rewrite num_vertices_add_vertex.
    split; intros Hf i j Hi Hj H; specialize (Hf i j Hi Hj H);
      now rewrite !label_add_vertex in * by assumption. }
  split; intros (lv & Hf); exists lv; now apply E.
Qed.
