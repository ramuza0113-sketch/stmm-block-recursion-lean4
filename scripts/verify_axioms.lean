import StmmBlockRecursion

/-!
# Automated Kernel Axiom Verification Script

Run via:
```bash
lake env lean scripts/verify_axioms.lean
```
Every declaration below must depend solely on Lean's standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom `axiom`s.
-/

-- Module 1 (`StmmBlockRecursion.Basic`): Universal Lifting Lemmas
#print axioms StmmBlockRecursion.intScheme_lifts_to_noncomm_ring
#print axioms StmmBlockRecursion.scaledIntScheme_to_ratScheme
#print axioms StmmBlockRecursion.ratScheme_lifts_to_q_algebra
#print axioms StmmBlockRecursion.isExactIntScheme_of_checkBool

-- Module 2 (`StmmBlockRecursion.Obstruction`): Theorems 1 & 2
#print axioms StmmBlockRecursion.fromBlocks_isSymm_iff
#print axioms StmmBlockRecursion.yeLim_sg222_defect
#print axioms StmmBlockRecursion.khoruzhii_ss222_true_symm_defect_11
#print axioms StmmBlockRecursion.exists_4x4_symm_counterexample
#print axioms StmmBlockRecursion.bilinear_factorization_finrank_le
#print axioms StmmBlockRecursion.skew_2m_dim_gt_kronecker_bound
#print axioms StmmBlockRecursion.symm_gram_2x2_block_identity
#print axioms StmmBlockRecursion.skew_gram_2x2_block_identity
#print axioms StmmBlockRecursion.skew_gram_strictUpper_splitting
#print axioms StmmBlockRecursion.upper_mul_any_splitting

-- Module 3 (`StmmBlockRecursion.CoupledRecursion`): Theorems 3 & 4
#print axioms StmmBlockRecursion.ggUp_to_ug_trilinear_duality
#print axioms StmmBlockRecursion.ug_to_ggUp_trilinear_duality
#print axioms StmmBlockRecursion.gt_iff_ggUp_transpose_duality
#print axioms StmmBlockRecursion.proportional_factors_symm_gram
#print axioms StmmBlockRecursion.khoruzhii_gt444_r9_nonsymmetric
#print axioms StmmBlockRecursion.single_recurrence_exact_solution
#print axioms StmmBlockRecursion.coupled_recurrence_exact_solution
#print axioms StmmBlockRecursion.gamma_4x4_and_st_kt_constants
#print axioms StmmBlockRecursion.rectangular_syrk_beats_tiled_all_six

-- Module 4 (`StmmBlockRecursion.WitnessesSquareRect`): Square & Rectangular Schemes
#print axioms StmmBlockRecursion.ggUp_3x3_r17_exact
#print axioms StmmBlockRecursion.ggUp_4x4_r34_exact
#print axioms StmmBlockRecursion.ggUpc_4x4_r26_exact
#print axioms StmmBlockRecursion.gtc_4x4_r26_exact
#print axioms StmmBlockRecursion.ggUpd_4x4_r22_exact
#print axioms StmmBlockRecursion.ggUp_3x2x3_r11_exact
#print axioms StmmBlockRecursion.gt_3x2x3_r11_exact
#print axioms StmmBlockRecursion.ggUp_4x2x4_r18_exact
#print axioms StmmBlockRecursion.gt_4x2x4_r18_exact
#print axioms StmmBlockRecursion.ggUp_3x4x3_r22_exact
#print axioms StmmBlockRecursion.gt_3x4x3_r22_exact
#print axioms StmmBlockRecursion.ggUp_4x3x4_r27_exact
#print axioms StmmBlockRecursion.gt_4x3x4_r27_exact
#print axioms StmmBlockRecursion.ggUp_4x5x4_r44_exact
#print axioms StmmBlockRecursion.gt_4x5x4_r44_exact
#print axioms StmmBlockRecursion.ggUp_5x3x5_r38_exact
#print axioms StmmBlockRecursion.gt_5x3x5_r38_exact
#print axioms StmmBlockRecursion.rectangular_ug_trmm_all_six_exact

-- Module 5 (`StmmBlockRecursion.WitnessesFrontier`): Theorem 5 (5x5 Q-Record & 6x6 Pioneers)
#print axioms StmmBlockRecursion.ss_5x5_r58_rat_exact
#print axioms StmmBlockRecursion.ggUpc_5x5_r54_exact
#print axioms StmmBlockRecursion.gtc_5x5_r54_exact
#print axioms StmmBlockRecursion.uu_6x6_r50_exact
#print axioms StmmBlockRecursion.ut_6x6_r50_rat_exact
#print axioms StmmBlockRecursion.kt_6x6_r57_exact
