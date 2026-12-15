(** * Results

    Report only: the headline theorems, each with its statement
    ([Check]) and the axioms it depends on ([Print Assumptions]). No
    definitions or proofs here. Source of the appendix inventory of
    mechanised results.

    Nothing imports this file. *)

From IFGraphData.Core Require Import Graph Similarity Fairness Checker CheckerProof.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import Structural CRSpec CRAlgorithm CRAlgorithmProof Automorphism AutViaCR.

(* ================================================================= *)
(** ** C2: the checker (distance + threshold; code in [Checker], proofs in [CheckerProof]) *)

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

Check check_attr_correct.
Print Assumptions check_attr_correct.

Check check_attr_complete.
Print Assumptions check_attr_complete.

Check check_ftu_correct.
Print Assumptions check_ftu_correct.

Check check_ftu_complete.
Print Assumptions check_ftu_complete.

Check ftu_dist_sens_irrelevant.
Print Assumptions ftu_dist_sens_irrelevant.

(* ================================================================= *)
(** ** Structural notions ([Structural]) *)

Check check_struct_correct.
Print Assumptions check_struct_correct.

Check check_struct_complete.
Print Assumptions check_struct_complete.

(* ================================================================= *)
(** ** C3: colour refinement (structural notion) *)

(** Specification ([CRSpec]). *)

Check CR_equiv.
Print Assumptions CR_equiv.

Check CR_0.
Print Assumptions CR_0.

Check CR_1_degree.
Print Assumptions CR_1_degree.

Check CR_refines_le.
Print Assumptions CR_refines_le.

Check CR_regular.
Print Assumptions CR_regular.

Check stable_at_n.
Print Assumptions stable_at_n.

Check CR_inf_sub_CR.
Print Assumptions CR_inf_sub_CR.

Check CR_inf_equiv.
Print Assumptions CR_inf_equiv.

(** Algorithm and checks ([CRAlgorithm], proofs in [CRAlgorithmProof]). *)

Check cr_run_iff.
Print Assumptions cr_run_iff.

Check cr_run_inf_iff.
Print Assumptions cr_run_inf_iff.

Check d_cr_iff_CR.
Print Assumptions d_cr_iff_CR.

Check d_cr_inf_iff_CR_inf.
Print Assumptions d_cr_inf_iff_CR_inf.

Check check_cr_correct.
Print Assumptions check_cr_correct.

Check check_cr_complete.
Print Assumptions check_cr_complete.

Check check_cr_inf_correct.
Print Assumptions check_cr_inf_correct.

Check check_cr_inf_complete.
Print Assumptions check_cr_inf_complete.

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
