(** * Results

    Report only: the headline theorems, each with its statement
    ([Check]) and the axioms it depends on ([Print Assumptions]). No
    definitions or proofs here. Source of the appendix inventory of
    mechanised results.

    Nothing imports this file. *)

From IFGraphData.Core Require Import Graph Similarity Fairness Checker.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import CRRelation CRColouring Automorphism AutViaCR.

(* ================================================================= *)
(** ** C2: the checker (distance + threshold) *)

Check check_dist_correct.
Print Assumptions check_dist_correct.

Check check_dist_complete.
Print Assumptions check_dist_complete.

Check check_table_correct.
Print Assumptions check_table_correct.

Check check_table_complete.
Print Assumptions check_table_complete.

Check fair_union.
Print Assumptions fair_union.

(* ================================================================= *)
(** ** Attribute notions *)

Check attr_dist_equal_attr.
Print Assumptions attr_dist_equal_attr.

Check check_ftu_correct.
Print Assumptions check_ftu_correct.

Check check_ftu_complete.
Print Assumptions check_ftu_complete.

Check ftu_dist_sens_irrelevant.
Print Assumptions ftu_dist_sens_irrelevant.

(* ================================================================= *)
(** ** C3: colour refinement (structural notion) *)

Check d_cr_iff_CR.
Print Assumptions d_cr_iff_CR.

Check check_cr_correct.
Print Assumptions check_cr_correct.

Check check_cr_complete.
Print Assumptions check_cr_complete.

Check crfrom_relb_iff.
Print Assumptions crfrom_relb_iff.

Check cr_colouring_agrees.
Print Assumptions cr_colouring_agrees.

Check CR_1_degree.
Print Assumptions CR_1_degree.

Check CR_equiv.
Print Assumptions CR_equiv.

Check CR_0.
Print Assumptions CR_0.

Check CR_refines_le.
Print Assumptions CR_refines_le.

Check CR_regular.
Print Assumptions CR_regular.

(* ================================================================= *)
(** ** Automorphic equivalence and colour refinement *)

Check Aut_equiv.
Print Assumptions Aut_equiv.

Check Aut_sub_CR.
Print Assumptions Aut_sub_CR.

Check CR_fair_Aut_fair.
Print Assumptions CR_fair_Aut_fair.

(* ================================================================= *)
(** ** Aut check via colour refinement (sound, not complete) *)

Check certify_aut_correct.
Print Assumptions certify_aut_correct.
