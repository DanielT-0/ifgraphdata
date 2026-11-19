(** * Results

    Report only: the headline theorems, each with its statement
    ([Check]) and the axioms it depends on ([Print Assumptions]). No
    definitions or proofs here. Source of the appendix inventory of
    mechanised results.

    Nothing imports this file. *)

From IFGraphData.Core Require Import Graph Similarity Fairness Checker.
From IFGraphData.AttributeNotions Require Import Attribute FTU.
From IFGraphData.StructuralNotions Require Import WLSpec WLAlgorithm Automorphism AutViaWL.

(* ================================================================= *)
(** ** C2: the checker (distance + threshold) *)

Check check_dist_correct.
Print Assumptions check_dist_correct.

Check check_dist_fair_iff.
Print Assumptions check_dist_fair_iff.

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
(** ** C3: WL (structural notion) *)

Check d_wl_iff_WLstruct.
Print Assumptions d_wl_iff_WLstruct.

Check check_wl_correct.
Print Assumptions check_wl_correct.

Check check_wl_fair_iff.
Print Assumptions check_wl_fair_iff.

Check wl_decides.
Print Assumptions wl_decides.

Check wl_specb_iff.
Print Assumptions wl_specb_iff.

Check WLstruct_1_degree.
Print Assumptions WLstruct_1_degree.

Check WL_trans.
Print Assumptions WL_trans.

(* ================================================================= *)
(** ** Automorphic equivalence and WL *)

Check AutStruct_sub_WLstruct.
Print Assumptions AutStruct_sub_WLstruct.

Check WLstruct_fair_AutStruct_fair.
Print Assumptions WLstruct_fair_AutStruct_fair.

Check WLstruct_regular.
Print Assumptions WLstruct_regular.

(* ================================================================= *)
(** ** AutStruct check via WL (sound, not complete) *)

Check certify_aut_correct.
Print Assumptions certify_aut_correct.
