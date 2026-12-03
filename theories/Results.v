(** * Results

    Report only: the headline theorems, each with its statement
    ([Check]) and the axioms it depends on ([Print Assumptions]). No
    definitions or proofs here. Source of the appendix inventory of
    mechanised results.

    Nothing imports this file. *)

From IFGraphData.Core Require Import Graph Similarity Fairness Checker.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import CRSpec CRAlgorithm Automorphism AutViaCR.

(* ================================================================= *)
(** ** C2: the checker (distance + threshold) *)

Check check_dist_correct.
Print Assumptions check_dist_correct.

Check check_dist_fair_iff.
Print Assumptions check_dist_fair_iff.

Check check_table_correct.
Print Assumptions check_table_correct.

Check check_table_fair_iff.
Print Assumptions check_table_fair_iff.

Check fair_union.
Print Assumptions fair_union.

(* ================================================================= *)
(** ** Attribute notions *)

Check attr_dist_equal_attr.
Print Assumptions attr_dist_equal_attr.

Check check_ftu_correct.
Print Assumptions check_ftu_correct.

Check check_ftu_fair_iff.
Print Assumptions check_ftu_fair_iff.

Check ftu_dist_sens_irrelevant.
Print Assumptions ftu_dist_sens_irrelevant.

(* ================================================================= *)
(** ** C3: colour refinement (structural notion) *)

Check d_cr_iff_CR.
Print Assumptions d_cr_iff_CR.

Check check_cr_correct.
Print Assumptions check_cr_correct.

Check check_cr_fair_iff.
Print Assumptions check_cr_fair_iff.

Check crfrom_decides.
Print Assumptions crfrom_decides.

Check cr_spec_iff.
Print Assumptions cr_spec_iff.

Check CR_decides.
Print Assumptions CR_decides.

Check CR_1_degree.
Print Assumptions CR_1_degree.

Check CR_equiv.
Print Assumptions CR_equiv.

(* ================================================================= *)
(** ** Automorphic equivalence and colour refinement *)

Check Aut_equiv.
Print Assumptions Aut_equiv.

Check Aut_sub_CR.
Print Assumptions Aut_sub_CR.

Check CR_fair_Aut_fair.
Print Assumptions CR_fair_Aut_fair.

Check CR_regular.
Print Assumptions CR_regular.

(* ================================================================= *)
(** ** Aut check via colour refinement (sound, not complete) *)

Check certify_aut_correct.
Print Assumptions certify_aut_correct.
