(** * Results

    Report only: the headline theorems, each with its statement
    ([Check]) and the axioms it depends on ([Print Assumptions]). No
    definitions or proofs here. Source of the appendix inventory of
    mechanised results.

    Nothing imports this file. *)

From IFGraphData.Core Require Import Graph Similarity Fairness Checker CheckerProof.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import Structural CRSpec CRAlgorithm CRAlgorithmProof Automorphism.
From IFGraphData Require Import Comparisons.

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


Check CR_1_degree.
Print Assumptions CR_1_degree.


Check CR_regular.
Print Assumptions CR_regular.

Check stable_at_n.
Print Assumptions stable_at_n.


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
(** ** Automorphic equivalence ([Automorphism]; compared in Ch. 6 only) *)

Check Aut_equiv.
Print Assumptions Aut_equiv.

(* ================================================================= *)
(** ** C4, Ch. 6.1: comparing through relations ([Fairness], [Comparisons]) *)

Check fair_antitone.
Print Assumptions fair_antitone.

Check violation_sub_on.
Print Assumptions violation_sub_on.

Check fair_union.
Print Assumptions fair_union.

Check fair_eq_closure.
Print Assumptions fair_eq_closure.

Check fair_implies_iff_sub_closure.
Print Assumptions fair_implies_iff_sub_closure.

Check fair_separation.
Print Assumptions fair_separation.

Check verdict_transfer.
Print Assumptions verdict_transfer.

(* ================================================================= *)
(** ** C4, Ch. 6.2: attribute-based notions ([Similarity], [Comparisons]) *)

Check within_mono.
Print Assumptions within_mono.

Check fair_within_iff.
Print Assumptions fair_within_iff.

Check fair_within_mono.
Print Assumptions fair_within_mono.

Check ftu_sub_more_sens.
Print Assumptions ftu_sub_more_sens.

Check ftu_fair_more_sens.
Print Assumptions ftu_fair_more_sens.

Check check_ftu_more_sens.
Print Assumptions check_ftu_more_sens.

(* ================================================================= *)
(** ** C4, Ch. 6.2: structural notions ([CRSpec], [Comparisons]) *)

Check CR_0.
Print Assumptions CR_0.

Check CR_refines_le.
Print Assumptions CR_refines_le.

Check CR_inf_sub_CR.
Print Assumptions CR_inf_sub_CR.

Check structural_chain.
Print Assumptions structural_chain.

Check CR_rounds_strict.
Print Assumptions CR_rounds_strict.

Check CR_rounds_strict_fair.
Print Assumptions CR_rounds_strict_fair.

Check CR_stable_eq.
Print Assumptions CR_stable_eq.

Check fair_CR_some_round_iff.
Print Assumptions fair_CR_some_round_iff.

Check check_cr_mono.
Print Assumptions check_cr_mono.

Check check_cr_check_cr_inf.
Print Assumptions check_cr_check_cr_inf.

Check CR_fair_Aut_fair.
Print Assumptions CR_fair_Aut_fair.

Check CR_inf_fair_Aut_fair.
Print Assumptions CR_inf_fair_Aut_fair.

Check check_cr_proves_Aut_fair.
Print Assumptions check_cr_proves_Aut_fair.

Check check_cr_inf_proves_Aut_fair.
Print Assumptions check_cr_inf_proves_Aut_fair.

(* ================================================================= *)
(** ** C4, Ch. 6.3: across kinds ([Comparisons]) *)

Check struct_implies_attr_iff.
Print Assumptions struct_implies_attr_iff.

Check attr_implies_struct_iff.
Print Assumptions attr_implies_struct_iff.

Check cr_attr_separate.
Print Assumptions cr_attr_separate.

Check cr_inf_attr_separate.
Print Assumptions cr_inf_attr_separate.

Check struct_dist_attr_determined.
Print Assumptions struct_dist_attr_determined.

(* ================================================================= *)
(** ** C4, Ch. 6.4: adding a vertex ([Comparisons]) *)

Check attr_dist_add_vertex.
Print Assumptions attr_dist_add_vertex.

Check ftu_dist_add_vertex.
Print Assumptions ftu_dist_add_vertex.

Check fair_add_vertex_attr.
Print Assumptions fair_add_vertex_attr.

Check violation_add_vertex_attr.
Print Assumptions violation_add_vertex_attr.

Check fair_add_vertex_ftu.
Print Assumptions fair_add_vertex_ftu.

Check violation_add_vertex_ftu.
Print Assumptions violation_add_vertex_ftu.

Check cr_add_vertex_breaks.
Print Assumptions cr_add_vertex_breaks.

Check cr_add_vertex_repairs.
Print Assumptions cr_add_vertex_repairs.
