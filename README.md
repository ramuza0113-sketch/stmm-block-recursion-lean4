# Formal Verification of Structured Fast Matrix Multiplication, Coupled Block Recursion, and Involutive Obstructions (`Lean 4` + `Mathlib`)

**Author:** Katsutoshi Hashimoto (Independent Researcher, Kyoto, Japan; ORCID: [`0009-0009-8292-5085`](https://orcid.org/0009-0009-8292-5085))  
**Toolchain:** `leanprover/lean4:v4.35.0` + `Mathlib v4.35.0`  
**Verification Standard:** `0 sorry`, `0 custom axioms`, `0 Lean.ofReduceBool` (pure kernel reduction), `0 compiler warnings`  
**Zenodo Software DOI (`v1.0.0`):** [`10.5281/zenodo.24702736`](https://doi.org/10.5281/zenodo.24702736) (Concept DOI: [`10.5281/zenodo.24702735`](https://doi.org/10.5281/zenodo.24702735))  
**Accompanying Preprint DOI (`v1.0.1`):** [`10.5281/zenodo.24715241`](https://doi.org/10.5281/zenodo.24715241) (Concept DOI: [`10.5281/zenodo.24702756`](https://doi.org/10.5281/zenodo.24702756))

This repository provides a complete, self-contained `Lean 4` formalization accompanying the paper:

> **Non-Commutative Block Recursion, Involutive Obstructions, and Bilinear Complexity of Structured Matrix Multiplication**

## Module Structure and Verified Theorems

| Module | Paper Counterpart | Main Verified Declarations |
| :--- | :--- | :--- |
| `StmmBlockRecursion/Basic.lean` | Section 2 | Matrix structure predicates (`IsUpperTri`, `IsLowerTri`, `IsSymmMat`, `IsSkewSymmMat`), universal non-commutative ring/algebra lifting (`intScheme_lifts_to_noncomm_ring`, `ratScheme_lifts_to_q_algebra`), denominator-clearing bridge (`scaledIntScheme_to_ratScheme`), and kernel-fast primitive-recursive tensor contraction (`isExactIntScheme_of_checkBool`). |
| `StmmBlockRecursion/Obstruction.lean` | Section 3 (Theorems 1 & 2) | Exact block-transpose characterization (`fromBlocks_isSymm_iff`), non-commutative block substitution defect formulas (`yeLim_sg222_defect`, `khoruzhii_ss222_true_symm_defect_11`), explicit `4 × 4` symmetric counterexample (`exists_4x4_symm_counterexample`), left-nondegenerate bilinear dimension obstruction (`bilinear_factorization_finrank_le`, `skew_2m_dim_gt_kronecker_bound`), and constructive `ℤ`-valid `2 × 2` block recurrences and structural-zero splittings for `st`, `kt`, `us`, `uk` (`symm_gram_2x2_block_identity`, `skew_gram_2x2_block_identity`, `skew_gram_strictUpper_splitting`, `upper_mul_any_splitting`). |
| `StmmBlockRecursion/CoupledRecursion.lean` | Section 4 (Theorems 4.1 & 4.2) | Canonical trilinear triality bijections linking `gg_up`, `gt`, and `ug` (`ggUp_to_ug_trilinear_duality`, `ug_to_ggUp_trilinear_duality`, `gt_iff_ggUp_transpose_duality`), algebraic separation of `gt` vs `gg_up` diagonal subproblems (`proportional_factors_symm_gram`, `khoruzhii_gt444_r9_nonsymmetric`), exact closed-form unrolling of coupled `(gt, gg_up)` recurrences (`coupled_recurrence_exact_solution`), asymptotic bounds `γ = 22/37 < 8/13`, `11/26 < 4/9`, `118/185 < 1` (`gamma_4x4_and_st_kt_constants`), and strict rectangular `SYRK`/`TRMM` improvements across all six aspect ratios (`rectangular_syrk_beats_tiled_all_six`). |
| `StmmBlockRecursion/WitnessesSquareRect.lean` | Sections 4 & 5 | Kernel-verified exact integer decompositions for square `gg_up` / `gt` (`3 × 3` rank 17, `4 × 4` rank 34, strict-upper `4 × 4` rank 22) and all twelve rectangular `gg_up` and `gt` (`SYRK`) schemes plus six dual `ug` (`TRMM`) schemes (`⟨3,2,3:11⟩`, `⟨4,2,4:18⟩`, `⟨3,4,3:22⟩`, `⟨4,3,4:27⟩`, `⟨4,5,4:44⟩`, `⟨5,3,5:38⟩`). |
| `StmmBlockRecursion/WitnessesFrontier.lean` | Section 5 (Theorem 5) | Kernel-verified `⟨5,5,5 : 58⟩_ss` rational decomposition over `ℤ[1/2] ⊂ ℚ` (`ss_5x5_r58_rat_exact`, improving the prior bound `59`), high-recursion `5 × 5` integer decompositions (`ggUpc_5x5_r54_exact`, `gtc_5x5_r54_exact`), and `6 × 6` pioneer decompositions (`uu_6x6_r50_exact`, `ut_6x6_r50_rat_exact`, `kt_6x6_r57_exact`). |

## Reproducing the Build and Axiom Audit

```bash
lake exe cache get   # Download precompiled Mathlib v4.35.0 cache
lake build           # Build all 5 modules (0 warnings, 0 errors)
lake env lean scripts/verify_axioms.lean
```
