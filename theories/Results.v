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
(** ** The checker (distance + threshold; code in [Checker], proofs in [CheckerProof]) *)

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
(** ** Colour refinement (structural notion) *)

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
(** ** Automorphic equivalence ([Automorphism]; only compared, no check of its own) *)

Check Aut_equiv.
Print Assumptions Aut_equiv.

(* ================================================================= *)
(** ** Comparisons: fairness and the equivalence closure ([Fairness], [Similarity], [Comparisons]) *)

Check fair_antitone.
Print Assumptions fair_antitone.

Check violation_sub_on.
Print Assumptions violation_sub_on.

Check fair_union.
Print Assumptions fair_union.

Check within_mono.
Print Assumptions within_mono.

Check eq_closure_equiv_on.
Print Assumptions eq_closure_equiv_on.

Check fair_eq_closure.
Print Assumptions fair_eq_closure.

Check fair_implies_iff_sub_closure.
Print Assumptions fair_implies_iff_sub_closure.

Check fair_separation.
Print Assumptions fair_separation.

Check fair_new_vertex_iff.
Print Assumptions fair_new_vertex_iff.

(* ================================================================= *)
(** ** Comparisons: the structural chain ([CRSpec], [Comparisons]) *)

Check CR_0.
Print Assumptions CR_0.

Check CR_refines_le.
Print Assumptions CR_refines_le.

Check CR_inf_sub_CR.
Print Assumptions CR_inf_sub_CR.

Check structural_chain.
Print Assumptions structural_chain.

Check structural_chain_strict.
Print Assumptions structural_chain_strict.

Check CR_rounds_strict.
Print Assumptions CR_rounds_strict.

Check CR_rounds_strict_fair.
Print Assumptions CR_rounds_strict_fair.

Check check_cr_inf_proves_Aut_fair.
Print Assumptions check_cr_inf_proves_Aut_fair.

(* ================================================================= *)
(** ** Comparisons: attribute-based against structural notions ([Comparisons]) *)

Check struct_not_implies_attr.
Print Assumptions struct_not_implies_attr.

Check attr_not_implies_struct.
Print Assumptions attr_not_implies_struct.

(* ================================================================= *)
(** ** Comparisons: adding a vertex ([Comparisons]) *)

Check fair_add_vertex_restrict.
Print Assumptions fair_add_vertex_restrict.

Check violation_add_vertex_extend.
Print Assumptions violation_add_vertex_extend.

Check fair_add_vertex_attr_iff.
Print Assumptions fair_add_vertex_attr_iff.

Check cr_add_vertex_breaks.
Print Assumptions cr_add_vertex_breaks.

Check cr_add_vertex_repairs.
Print Assumptions cr_add_vertex_repairs.
