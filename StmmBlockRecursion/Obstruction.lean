module

public import StmmBlockRecursion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Involutive Block-Transpose Obstructions and Constructive `ℤ`-Valid Reductions

This module formalizes **Theorem 1** and **Theorem 2** of the paper:
1. **Theorem 1(a)** (`yeLim_sg222_defect`, `khoruzhii_ss222_true_symm_defect_11`, and
   `exists_4x4_symm_counterexample`): Direct block substitution of scalar symmetric/skew-symmetric
   schemes (`sg`, `ss`) onto `m × m` matrix blocks computes the ring-symmetric product (`A₂₁ = A₁₂`)
   rather than the matrix-transpose product (`A₂₁ = A₁₂ᵀ`), incurring an explicit non-commutative
   defect whenever `A₁₂ᵀ ≠ A₁₂`.
2. **Theorem 1(b)** (`bilinear_factorization_finrank_le` and `skew_2m_dim_gt_kronecker_bound`):
   Left-nondegenerate bilinear maps cannot factor linearly through a domain of smaller dimension;
   since `m² < m(2m - 1)` for all `m ≥ 2`, `2m × 2m` skew-symmetric multiplication cannot factor
   through the Kronecker lift of the rank-1 `2 × 2` skew-symmetric tensor.
3. **Theorem 2** (`symm_gram_2x2_block_identity`, `skew_gram_2x2_block_identity`,
   `skew_gram_strictUpper_splitting`, `upper_mul_any_splitting`): Exact `ℤ`-valid block recurrences
   and structural-zero splittings for `st`, `kt`, `us`, and `uk`.
-/

@[expose] public section

namespace StmmBlockRecursion

open scoped BigOperators Matrix

/-!
## Theorem 1(a): Block-Transpose Characterization and Non-Commutative Substitution Defects
-/

/-- A `2 × 2` block matrix over a ring is symmetric iff its diagonal blocks are symmetric and its
lower-left block equals the transpose of its upper-right block (`A₂₁ = A₁₂ᵀ`). -/
theorem fromBlocks_isSymm_iff {m : ℕ} {R : Type*}
    (A11 A12 A21 A22 : Matrix (Fin m) (Fin m) R) :
    (Matrix.fromBlocks A11 A12 A21 A22)ᵀ = Matrix.fromBlocks A11 A12 A21 A22 ↔
      A11ᵀ = A11 ∧ A22ᵀ = A22 ∧ A21 = A12ᵀ := by
  rw [Matrix.fromBlocks_transpose]
  constructor
  · intro h
    have h11 : A11ᵀ = A11 := by
      ext i j; exact congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
    have h21 : A12ᵀ = A21 := by
      ext i j; exact congr_fun (congr_fun h (Sum.inr i)) (Sum.inl j)
    have h22 : A22ᵀ = A22 := by
      ext i j; exact congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)
    exact ⟨h11, h22, h21.symm⟩
  · rintro ⟨h11, h22, rfl⟩
    rw [h11, h22, Matrix.transpose_transpose]

/-- The classical 6-multiplication `⟨2,2,2 : 6⟩_sg` block evaluation (columnwise Ye-Lim scheme). -/
def yeLim_sg222_block {m : ℕ} {R : Type*} [Ring R]
    (A11 A12 A22 B11 B12 B21 B22 : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  let p1 := A12 * (B11 + B21)
  let p2 := (A11 - A12) * B11
  let p3 := (A22 - A12) * B21
  let q1 := A12 * (B12 + B22)
  let q2 := (A11 - A12) * B12
  let q3 := (A22 - A12) * B22
  Matrix.fromBlocks (p2 + p1) (q2 + q1) (p1 + p3) (q1 + q3)

/-- `yeLim_sg222_block` computes the exact product when `A₂₁ = A₁₂` (ring symmetry without transpose). -/
theorem yeLim_sg222_ringSymm_correct {m : ℕ} {R : Type*} [Ring R]
    (A11 A12 A22 B11 B12 B21 B22 : Matrix (Fin m) (Fin m) R) :
    yeLim_sg222_block A11 A12 A22 B11 B12 B21 B22 =
      Matrix.fromBlocks A11 A12 A12 A22 * Matrix.fromBlocks B11 B12 B21 B22 := by
  simp only [yeLim_sg222_block, Matrix.fromBlocks_multiply]
  congr 1 <;> noncomm_ring

/-- **Exact Block-Transpose Defect Formula for `sg-222`**:
On a true symmetric block matrix (`A₂₁ = A₁₂ᵀ`), direct block substitution of `⟨2,2,2 : 6⟩_sg`
misses the lower blocks by `(A₁₂ᵀ - A₁₂) * B₁₁` and `(A₁₂ᵀ - A₁₂) * B₁₂`. -/
theorem yeLim_sg222_defect {m : ℕ} {R : Type*} [Ring R]
    (A11 A12 A22 B11 B12 B21 B22 : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks A11 A12 A12ᵀ A22 * Matrix.fromBlocks B11 B12 B21 B22 -
        yeLim_sg222_block A11 A12 A22 B11 B12 B21 B22 =
      Matrix.fromBlocks 0 0 ((A12ᵀ - A12) * B11) ((A12ᵀ - A12) * B12) := by
  rw [yeLim_sg222_ringSymm_correct, sub_eq_add_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  congr 1
  · abel
  · abel
  · noncomm_ring
  · noncomm_ring

/-- Scaled (`× 2`) evaluation of Khoruzhii-Gelss-Pokutta's `⟨2,2,2 : 5⟩_ss` scheme (Fig. 7). -/
def khoruzhii_ss222_scaled {m : ℕ} {R : Type*} [Ring R]
    (A11 A12 A22 B11 B12 B22 : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  let m1_2 := (2 : ℤ) • ((A12 - A22) * (B12 - B22))
  let m2_2 := (A11 + A12) * (B11 + B12)
  let m3_2 := (2 : ℤ) • ((A11 - A22) * B12)
  let m4_2 := (A11 - A12) * (B11 - B12)
  let m5_2 := (2 : ℤ) • (A12 * (B11 - B22))
  Matrix.fromBlocks
    (m2_2 + m4_2)
    (m2_2 - m4_2 - m5_2)
    (m2_2 - m3_2 - m4_2)
    (m1_2 + m2_2 - m3_2 - m4_2 - m5_2)

/-- `khoruzhii_ss222_scaled` computes `2 • (A * B)` when `A₂₁ = A₁₂` and `B₂₁ = B₁₂`. -/
theorem khoruzhii_ss222_ringSymm_correct {m : ℕ} {R : Type*} [Ring R]
    (A11 A12 A22 B11 B12 B22 : Matrix (Fin m) (Fin m) R) :
    khoruzhii_ss222_scaled A11 A12 A22 B11 B12 B22 =
      (2 : ℤ) • (Matrix.fromBlocks A11 A12 A12 A22 * Matrix.fromBlocks B11 B12 B12 B22) := by
  simp only [khoruzhii_ss222_scaled, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  congr 1 <;> noncomm_ring

/-- **Exact Upper-Left Block Defect of `ss-222` on True Symmetric Block Matrices**:
On true `2m × 2m` symmetric matrices (`A₂₁ = A₁₂ᵀ`, `B₂₁ = B₁₂ᵀ`), the `(1,1)` block of
`2 • (A * B) - khoruzhii_ss222_scaled` equals `2 • (A₁₂ * (B₁₂ᵀ - B₁₂))`. -/
theorem khoruzhii_ss222_true_symm_defect_11 {m : ℕ} {R : Type*} [Ring R]
    (A11 A12 B11 B12 : Matrix (Fin m) (Fin m) R) :
    ((2 : ℤ) • (A11 * B11 + A12 * B12ᵀ)) -
        ((A11 + A12) * (B11 + B12) + (A11 - A12) * (B11 - B12)) =
      (2 : ℤ) • (A12 * (B12ᵀ - B12)) := by
  noncomm_ring

/-- Explicit `2 × 2` off-diagonal block witness (`m = 2`) over `ℤ` for which `sg-222` and `ss-222`
both fail on genuine `4 × 4` symmetric matrices. -/
theorem exists_4x4_symm_counterexample :
    ∃ (A11 A12 A22 B11 B12 B22 : Matrix (Fin 2) (Fin 2) ℤ),
      let A := Matrix.fromBlocks A11 A12 A12ᵀ A22
      let B := Matrix.fromBlocks B11 B12 B12ᵀ B22
      Aᵀ = A ∧ Bᵀ = B ∧
      yeLim_sg222_block A11 A12 A22 B11 B12 B12ᵀ B22 ≠ A * B ∧
      khoruzhii_ss222_scaled A11 A12 A22 B11 B12 B22 ≠ (2 : ℤ) • (A * B) := by
  refine ⟨0, !![0, 1; 0, 0], 0, !![1, 0; 0, 1], !![0, 1; 0, 0], 0, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fromBlocks_isSymm_iff]
    exact ⟨Matrix.transpose_zero, Matrix.transpose_zero, rfl⟩
  · rw [fromBlocks_isSymm_iff]
    refine ⟨?_, Matrix.transpose_zero, rfl⟩
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro hEq
    have hSub : Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℤ) !![0, 1; 0, 0] !![0, 1; 0, 0]ᵀ 0 *
        Matrix.fromBlocks !![1, 0; 0, 1] !![0, 1; 0, 0] !![0, 1; 0, 0]ᵀ 0 -
        yeLim_sg222_block 0 !![0, 1; 0, 0] 0 !![1, 0; 0, 1] !![0, 1; 0, 0] !![0, 1; 0, 0]ᵀ 0 = 0 :=
      sub_eq_zero.mpr hEq.symm
    rw [yeLim_sg222_defect] at hSub
    have hEntry := congr_fun (congr_fun hSub (Sum.inr 1)) (Sum.inl 0)
    revert hEntry
    decide
  · intro hEq
    have hEntry := congr_fun (congr_fun hEq (Sum.inl 0)) (Sum.inl 0)
    revert hEntry
    decide

/-!
## Theorem 1(b): Flattening-Rank / Dimension Obstruction for Linear Bilinear Reductions
-/

/-- If a left-nondegenerate bilinear map `B : U × V → W` factors through `B₀ : U₀ × V₀ → W₀`
via `F`-linear maps `(Φ, Ψ, Ω)`, then `Φ` is injective and `finrank F U ≤ finrank F U₀`. -/
theorem bilinear_factorization_finrank_le
    {F U V W U0 V0 W0 : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [AddCommGroup U0] [Module F U0] [FiniteDimensional F U0]
    [AddCommGroup V0] [Module F V0]
    [AddCommGroup W0] [Module F W0]
    (B : U →ₗ[F] V →ₗ[F] W) (B0 : U0 →ₗ[F] V0 →ₗ[F] W0)
    (hNondeg : ∀ u : U, u ≠ 0 → ∃ v : V, B u v ≠ 0)
    (Φ : U →ₗ[F] U0) (Ψ : V →ₗ[F] V0) (Ω : W0 →ₗ[F] W)
    (hFactor : ∀ (u : U) (v : V), B u v = Ω (B0 (Φ u) (Ψ v))) :
    Module.finrank F U ≤ Module.finrank F U0 := by
  apply LinearMap.finrank_le_finrank_of_injective
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hu0
  rcases hNondeg u hu0 with ⟨v, hv⟩
  apply hv
  rw [hFactor u v, hu, map_zero, LinearMap.zero_apply, map_zero]

/-- For every block size `m ≥ 2`, the dimension `m(2m - 1)` of `Skew_{2m}(F)` strictly exceeds the
dimension `m²` of `Skew₂(F) ⊗ M_m(F)` (the mode-1 flattening space of `T_{kk,2} ⊗ T_{gg,m}`). -/
theorem skew_2m_dim_gt_kronecker_bound {m : ℕ} (hm : 2 ≤ m) :
    m * m < m * (2 * m - 1) := by
  rcases m with _ | _ | k
  · omega
  · omega
  · change (k + 2) * (k + 2) < (k + 2) * (2 * k + 3)
    nlinarith

/-!
## Theorem 2: Constructive `ℤ`-Valid Block Recurrences and Structural-Zero Splittings
-/

/-- Exact `2 × 2` block recurrence identity for symmetric Gram products (`st`: `C = A Aᵀ = A²`)
over any commutative ring `R`, requiring `2` `st` calls, `2` `gt` calls, and `2` `sg`/`gg` calls. -/
theorem symm_gram_2x2_block_identity {m : ℕ} {R : Type*} [CommRing R]
    {A11 A22 : Matrix (Fin m) (Fin m) R} (h11 : A11ᵀ = A11) (h22 : A22ᵀ = A22)
    (A12 : Matrix (Fin m) (Fin m) R) :
    let A := Matrix.fromBlocks A11 A12 A12ᵀ A22
    Aᵀ = A ∧
    A * Aᵀ = Matrix.fromBlocks
      (A11 * A11ᵀ + A12 * A12ᵀ)
      (A11 * A12 + A12 * A22)
      (A12ᵀ * A11 + A22 * A12ᵀ)
      (A12ᵀ * A12 + A22 * A22ᵀ) := by
  dsimp only
  have hSym : (Matrix.fromBlocks A11 A12 A12ᵀ A22)ᵀ = Matrix.fromBlocks A11 A12 A12ᵀ A22 := by
    rw [fromBlocks_isSymm_iff]
    exact ⟨h11, h22, rfl⟩
  refine ⟨hSym, ?_⟩
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_transpose, Matrix.fromBlocks_multiply]
  congr 1
  · rw [h22]
  · rw [h11]

/-- Exact `2 × 2` block recurrence identity for skew-symmetric Gram products (`kt`: `C = K Kᵀ`)
over any commutative ring `R`, requiring `2` `kt` calls, `2` `gt` calls, and `2` `gg` calls. -/
theorem skew_gram_2x2_block_identity {m : ℕ} {R : Type*} [CommRing R]
    {K11 K22 : Matrix (Fin m) (Fin m) R} (h11 : K11ᵀ = -K11) (h22 : K22ᵀ = -K22)
    (K12 : Matrix (Fin m) (Fin m) R) :
    let K := Matrix.fromBlocks K11 K12 (-K12ᵀ) K22
    Kᵀ = -K ∧
    K * Kᵀ = Matrix.fromBlocks
      (K11 * K11ᵀ + K12 * K12ᵀ)
      (-K11 * K12 + K12 * K22ᵀ)
      (-(K12ᵀ * K11ᵀ) + K22 * K12ᵀ)
      (K12ᵀ * K12 + K22 * K22ᵀ) := by
  dsimp only
  have hSkew : (Matrix.fromBlocks K11 K12 (-K12ᵀ) K22)ᵀ = -Matrix.fromBlocks K11 K12 (-K12ᵀ) K22 := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
      h11, h22, Matrix.fromBlocks_neg, neg_neg]
  refine ⟨hSkew, ?_⟩
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.fromBlocks_multiply]
  congr 1 <;> noncomm_ring

/-- **Division-Free Triangular Splitting for `kt` over Arbitrary Rings (`ℤ` included)**:
For any skew-symmetric matrix `K`, letting `U = strictUpperPart K`, the upper-triangular part of
`K Kᵀ` reduces identically to two `ut` products (`U Uᵀ` and `Uᵀ U`) minus one `uu` product (`U²`). -/
theorem skew_gram_strictUpper_splitting {n : ℕ} {R : Type*} [Ring R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsSkewSymmMat K) :
    let U := strictUpperPart K
    upperPart (K * Kᵀ) = upperPart (U * Uᵀ) + upperPart (Uᵀ * U) - upperPart (U * U) := by
  dsimp only
  set U := strictUpperPart K
  have hU_strict : IsStrictUpperTri U := isStrictUpperTri_strictUpperPart K
  have hUT_strict : IsStrictLowerTri Uᵀ := isStrictLowerTri_transpose_of_isStrictUpperTri hU_strict
  have hUT2_strict : IsStrictLowerTri (Uᵀ * Uᵀ) := isStrictLowerTri_mul hUT_strict hUT_strict
  have hUT2_zero : upperPart (Uᵀ * Uᵀ) = 0 := upperPart_eq_zero_of_isStrictLowerTri hUT2_strict
  have hK_eq : K = U - Uᵀ := skewSymm_eq_strictUpper_sub_transpose hK
  have hKKT : K * Kᵀ = (U * Uᵀ + Uᵀ * U - U * U) - Uᵀ * Uᵀ := by
    rw [hK_eq]
    have hKT : (U - Uᵀ)ᵀ = Uᵀ - U := by
      ext i j; simp [Matrix.transpose_apply]
    rw [hKT]
    noncomm_ring
  rw [hKKT, upperPart_sub, hUT2_zero, sub_zero, upperPart_sub, upperPart_add]

/-- **Division-Free Structural-Zero Splitting for `us` and `uk` over Arbitrary Rings**:
Every product `U * B` with `U` upper-triangular decomposes into one `uu` product `U * upperPart B`
plus one `ul` product `U * strictLowerPart B`, requiring zero divisions by `2`. -/
theorem upper_mul_any_splitting {n : ℕ} {R : Type*} [NonAssocRing R]
    (U B : Matrix (Fin n) (Fin n) R) :
    IsUpperTri (upperPart B) ∧
    IsLowerTri (strictLowerPart B) ∧
    U * B = U * upperPart B + U * strictLowerPart B := by
  refine ⟨isUpperTri_upperPart B,
    isLowerTri_of_isStrictLowerTri (isStrictLowerTri_strictLowerPart B), ?_⟩
  conv_lhs => rw [matrix_eq_upperPart_add_strictLowerPart B]
  rw [mul_add]

end StmmBlockRecursion
