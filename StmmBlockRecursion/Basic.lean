module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic

/-!
# Structured Matrix Predicates and Non-Commutative Bilinear Tensor Lifting

This module defines the fundamental matrix structure predicates (`IsUpperTri`, `IsStrictUpperTri`,
`IsLowerTri`, `IsStrictLowerTri`, `IsSymmMat`, `IsSkewSymmMat`), triangular projections
(`upperPart`, `strictUpperPart`, `strictLowerPart`), and 3-way bilinear tensor decompositions over
`ℤ` and `ℚ`, together with the universal lifting theorems from scalar decompositions to arbitrary
non-commutative rings and algebras (in particular block matrix rings `Matrix (Fin m) (Fin m) R`).
-/

@[expose] public section

namespace StmmBlockRecursion

open scoped BigOperators Matrix

/-- Upper-triangular predicate on `n × n` matrices: entries strictly below the diagonal vanish. -/
def IsUpperTri {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → A i j = 0

/-- Strictly upper-triangular predicate: entries on and below the diagonal vanish. -/
def IsStrictUpperTri {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → A i j = 0

/-- Lower-triangular predicate on `n × n` matrices: entries strictly above the diagonal vanish. -/
def IsLowerTri {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i < j → A i j = 0

/-- Strictly lower-triangular predicate: entries on and above the diagonal vanish. -/
def IsStrictLowerTri {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≤ j → A i j = 0

/-- Symmetric matrix predicate `Aᵀ = A`. -/
def IsSymmMat {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  Aᵀ = A

/-- Skew-symmetric matrix predicate `Aᵀ = -A` with explicit zero diagonal (valid in all characteristics). -/
def IsSkewSymmMat {n : ℕ} {R : Type*} [Neg R] [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  Aᵀ = -A ∧ ∀ i : Fin n, A i i = 0

/-- Projection onto the upper-triangular part (including the main diagonal). -/
def upperPart {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if i ≤ j then A i j else 0

/-- Projection onto the strictly upper-triangular part (excluding the main diagonal). -/
def strictUpperPart {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if i < j then A i j else 0

/-- Projection onto the strictly lower-triangular part (excluding the main diagonal). -/
def strictLowerPart {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => if j < i then A i j else 0

lemma isUpperTri_upperPart {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    IsUpperTri (upperPart A) := by
  intro i j hji
  simp [upperPart, not_le_of_gt hji]

lemma isStrictUpperTri_strictUpperPart {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) : IsStrictUpperTri (strictUpperPart A) := by
  intro i j hji
  simp [strictUpperPart, not_lt_of_ge hji]

lemma isUpperTri_of_isStrictUpperTri {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStrictUpperTri A) : IsUpperTri A :=
  fun i j hji => h i j (le_of_lt hji)

lemma isStrictLowerTri_strictLowerPart {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) : IsStrictLowerTri (strictLowerPart A) := by
  intro i j hij
  simp [strictLowerPart, not_lt_of_ge hij]

lemma isLowerTri_of_isStrictLowerTri {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStrictLowerTri A) : IsLowerTri A :=
  fun i j hij => h i j (le_of_lt hij)

lemma isStrictLowerTri_transpose_of_isStrictUpperTri {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (h : IsStrictUpperTri A) : IsStrictLowerTri Aᵀ := by
  intro i j hij
  exact h j i hij

lemma matrix_eq_upperPart_add_strictLowerPart {n : ℕ} {R : Type*} [AddZeroClass R]
    (A : Matrix (Fin n) (Fin n) R) :
    A = upperPart A + strictLowerPart A := by
  ext i j
  by_cases hij : i ≤ j
  · have hnot : ¬ j < i := not_lt_of_ge hij
    simp [upperPart, strictLowerPart, hij, hnot]
  · have hlt : j < i := lt_of_not_ge hij
    simp [upperPart, strictLowerPart, hij, hlt]

lemma skewSymm_eq_strictUpper_sub_transpose {n : ℕ} {R : Type*} [AddGroup R]
    {K : Matrix (Fin n) (Fin n) R} (hK : IsSkewSymmMat K) :
    K = strictUpperPart K - (strictUpperPart K)ᵀ := by
  rcases hK with ⟨hT, hDiag⟩
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hnot : ¬ j < i := asymm hij
    simp [strictUpperPart, hij, hnot]
  · simp [strictUpperPart, hDiag i]
  · have hnot : ¬ i < j := asymm hji
    have hij_entry : K j i = -K i j := by
      have h1 : Kᵀ i j = (-K) i j := congr_fun (congr_fun hT i) j
      simpa [Matrix.transpose_apply] using h1
    simp [strictUpperPart, hji, hnot, hij_entry]

lemma isUpperTri_mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : k < i
  · rw [hA i k hik, zero_mul]
  · have hki : i ≤ k := le_of_not_gt hik
    have hjk : j < k := lt_of_lt_of_le hji hki
    rw [hB k j hjk, mul_zero]

lemma isStrictLowerTri_mul {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsStrictLowerTri A) (hB : IsStrictLowerTri B) :
    IsStrictLowerTri (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i ≤ k
  · rw [hA i k hik, zero_mul]
  · have hki : k < i := lt_of_not_ge hik
    have hkj : k ≤ j := le_trans (le_of_lt hki) hij
    rw [hB k j hkj, mul_zero]

lemma upperPart_eq_zero_of_isStrictLowerTri {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsStrictLowerTri A) :
    upperPart A = 0 := by
  ext i j
  by_cases hij : i ≤ j
  · simp [upperPart, hij, hA i j hij]
  · simp [upperPart, hij]

lemma upperPart_add {n : ℕ} {R : Type*} [AddZeroClass R]
    (A B : Matrix (Fin n) (Fin n) R) :
    upperPart (A + B) = upperPart A + upperPart B := by
  ext i j
  by_cases hij : i ≤ j <;> simp [upperPart, hij]

lemma upperPart_sub {n : ℕ} {R : Type*} [SubNegZeroMonoid R]
    (A B : Matrix (Fin n) (Fin n) R) :
    upperPart (A - B) = upperPart A - upperPart B := by
  ext i j
  by_cases hij : i ≤ j <;> simp [upperPart, hij]

/-!
## Exact 3-Way Bilinear Tensor Decompositions and Universal Non-Commutative Lifting
-/

/-- Exact integer rank-`r` decomposition of a 3-way tensor `T`. -/
def IsExactIntScheme {r nU nV nW : ℕ}
    (U : Fin r → Fin nU → ℤ) (V : Fin r → Fin nV → ℤ) (W : Fin r → Fin nW → ℤ)
    (T : Fin nU → Fin nV → Fin nW → ℤ) : Prop :=
  ∀ i : Fin nU, ∀ j : Fin nV, ∀ k : Fin nW,
    (∑ q : Fin r, U q i * V q j * W q k) = T i j k

/-- Exact integer decomposition after clearing rational denominators by `scale`. -/
def IsExactScaledIntScheme {r nU nV nW : ℕ} (scale : ℤ)
    (U : Fin r → Fin nU → ℤ) (V : Fin r → Fin nV → ℤ) (W : Fin r → Fin nW → ℤ)
    (T : Fin nU → Fin nV → Fin nW → ℤ) : Prop :=
  ∀ i : Fin nU, ∀ j : Fin nV, ∀ k : Fin nW,
    (∑ q : Fin r, U q i * V q j * W q k) = scale * T i j k

/-- Exact rational rank-`r` decomposition of a 3-way tensor `T`. -/
def IsExactRatScheme {r nU nV nW : ℕ}
    (U : Fin r → Fin nU → ℚ) (V : Fin r → Fin nV → ℚ) (W : Fin r → Fin nW → ℚ)
    (T : Fin nU → Fin nV → Fin nW → ℚ) : Prop :=
  ∀ i : Fin nU, ∀ j : Fin nV, ∀ k : Fin nW,
    (∑ q : Fin r, U q i * V q j * W q k) = T i j k

/-- Helper lemma: integer scalar multiplication commutes across non-commutative ring multiplication. -/
lemma zsmul_mul_zsmul_zsmul {S : Type*} [Ring S] (u v w : ℤ) (a b : S) :
    w • ((u • a) * (v • b)) = (u * v * w) • (a * b) := by
  simp only [zsmul_eq_mul, Int.cast_mul]
  calc
    (w : S) * ((u : S) * a * ((v : S) * b))
      = (w : S) * ((u : S) * (a * (v : S)) * b) := by simp only [mul_assoc]
    _ = (w : S) * ((u : S) * ((v : S) * a) * b) := by rw [(Int.cast_commute v a).eq]
    _ = ((w : S) * ((u : S) * (v : S))) * (a * b) := by simp only [mul_assoc]
    _ = (((u : S) * (v : S)) * (w : S)) * (a * b) := by
        have hw : (w : S) * ((u * v : ℤ) : S) = ((u * v : ℤ) : S) * (w : S) :=
          (Int.cast_commute w ((u * v : ℤ) : S)).eq
        push_cast at hw
        rw [hw]
    _ = ((u : S) * (v : S) * (w : S)) * (a * b) := by simp only [mul_assoc]

/-- Short-circuited primitive-recursive 3-factor contraction for fast kernel `decide` proofs. -/
def finDot3 : ∀ (r : ℕ), (Fin r → ℤ) → (Fin r → ℤ) → (Fin r → ℤ) → ℤ
  | 0, _, _, _ => 0
  | r + 1, u, v, w =>
      let u0 := u 0
      let rest := finDot3 r (fun q => u q.succ) (fun q => v q.succ) (fun q => w q.succ)
      if u0 == 0 then rest
      else
        let v0 := v 0
        if v0 == 0 then rest
        else u0 * v0 * w 0 + rest

lemma finDot3_eq_sum : ∀ (r : ℕ) (u v w : Fin r → ℤ),
    finDot3 r u v w = ∑ q : Fin r, u q * v q * w q
  | 0, _, _, _ => by simp [finDot3]
  | r + 1, u, v, w => by
      rw [Fin.sum_univ_succ]
      simp only [finDot3]
      by_cases hu : (u 0 == 0) = true
      · have hu0 : u 0 = 0 := beq_iff_eq.mp hu
        simp [hu0, finDot3_eq_sum r]
      · simp only [hu]
        by_cases hv : (v 0 == 0) = true
        · have hv0 : v 0 = 0 := beq_iff_eq.mp hv
          simp [hv0, finDot3_eq_sum r]
        · simp [hv, finDot3_eq_sum r]

/-- Primitive-recursive universal quantifier over `Fin n` avoiding `Finset` overhead in kernel `decide`. -/
def forallFin : ∀ (n : ℕ), (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && forallFin n (fun i => p i.succ)

lemma forallFin_eq_true_iff : ∀ {n : ℕ} {p : Fin n → Bool},
    forallFin n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
      simp only [forallFin, Bool.and_eq_true, forallFin_eq_true_iff]
      exact ⟨fun ⟨h0, hs⟩ => Fin.cases h0 hs, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Fast boolean verifier for scaled integer tensor decompositions. -/
def checkScaledIntSchemeBool {r nU nV nW : ℕ} (scale : ℤ)
    (U : Fin r → Fin nU → ℤ) (V : Fin r → Fin nV → ℤ) (W : Fin r → Fin nW → ℤ)
    (T : Fin nU → Fin nV → Fin nW → ℤ) : Bool :=
  forallFin nU fun i =>
    forallFin nV fun j =>
      forallFin nW fun k =>
        finDot3 r (fun q => U q i) (fun q => V q j) (fun q => W q k) == scale * T i j k

theorem isExactScaledIntScheme_of_checkBool {r nU nV nW : ℕ} {scale : ℤ}
    {U : Fin r → Fin nU → ℤ} {V : Fin r → Fin nV → ℤ} {W : Fin r → Fin nW → ℤ}
    {T : Fin nU → Fin nV → Fin nW → ℤ}
    (h : checkScaledIntSchemeBool scale U V W T = true) :
    IsExactScaledIntScheme scale U V W T := by
  intro i j k
  have h1 := (forallFin_eq_true_iff.mp h) i
  have h2 := (forallFin_eq_true_iff.mp h1) j
  have h3 := beq_iff_eq.mp ((forallFin_eq_true_iff.mp h2) k)
  rwa [finDot3_eq_sum] at h3

theorem isExactIntScheme_of_checkBool {r nU nV nW : ℕ}
    {U : Fin r → Fin nU → ℤ} {V : Fin r → Fin nV → ℤ} {W : Fin r → Fin nW → ℤ}
    {T : Fin nU → Fin nV → Fin nW → ℤ}
    (h : checkScaledIntSchemeBool 1 U V W T = true) :
    IsExactIntScheme U V W T := by
  have hs := isExactScaledIntScheme_of_checkBool h
  intro i j k
  simpa only [one_mul] using hs i j k

/--
**Universal Non-Commutative Ring Lifting Lemma (`ℤ` schemes)**:
Every exact integer bilinear scheme `(U, V, W)` for a tensor `T` holds identically when evaluated
on arbitrary elements `A : Fin nU → S` and `B : Fin nV → S` of *any* (not necessarily commutative)
ring `S`—in particular `S = Matrix (Fin m) (Fin m) R` for arbitrary block size `m`.
-/
theorem intScheme_lifts_to_noncomm_ring {r nU nV nW : ℕ}
    {U : Fin r → Fin nU → ℤ} {V : Fin r → Fin nV → ℤ} {W : Fin r → Fin nW → ℤ}
    {T : Fin nU → Fin nV → Fin nW → ℤ}
    (hT : IsExactIntScheme U V W T)
    {S : Type*} [Ring S] (A : Fin nU → S) (B : Fin nV → S) (k : Fin nW) :
    (∑ q : Fin r, W q k • ((∑ i : Fin nU, U q i • A i) * (∑ j : Fin nV, V q j • B j))) =
      ∑ i : Fin nU, ∑ j : Fin nV, T i j k • (A i * B j) := by
  classical
  have expand_term : ∀ q : Fin r,
      W q k • ((∑ i : Fin nU, U q i • A i) * (∑ j : Fin nV, V q j • B j)) =
        ∑ i : Fin nU, ∑ j : Fin nV, (U q i * V q j * W q k) • (A i * B j) := by
    intro q
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.smul_sum, zsmul_mul_zsmul_zsmul]
  simp_rw [expand_term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, hT i j k]

/--
**Denominator-Clearing Bridge (`ℤ` to `ℚ`)**:
An exact scaled integer identity with factor `sU * sV * sW ≠ 0` immediately yields an exact
rational bilinear scheme over `ℚ`.
-/
theorem scaledIntScheme_to_ratScheme {r nU nV nW : ℕ} {sU sV sW : ℤ}
    (hsU : sU ≠ 0) (hsV : sV ≠ 0) (hsW : sW ≠ 0)
    {U : Fin r → Fin nU → ℤ} {V : Fin r → Fin nV → ℤ} {W : Fin r → Fin nW → ℤ}
    {T : Fin nU → Fin nV → Fin nW → ℤ}
    (hScaled : IsExactScaledIntScheme (sU * sV * sW) U V W T) :
    IsExactRatScheme
      (fun q i => (U q i : ℚ) / (sU : ℚ))
      (fun q j => (V q j : ℚ) / (sV : ℚ))
      (fun q k => (W q k : ℚ) / (sW : ℚ))
      (fun i j k => (T i j k : ℚ)) := by
  intro i j k
  have hsUQ : (sU : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsU
  have hsVQ : (sV : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsV
  have hsWQ : (sW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsW
  have hCast : (∑ q : Fin r, (U q i : ℚ) * (V q j : ℚ) * (W q k : ℚ)) =
      (sU : ℚ) * (sV : ℚ) * (sW : ℚ) * (T i j k : ℚ) := by
    exact_mod_cast hScaled i j k
  calc
    (∑ q : Fin r, ((U q i : ℚ) / (sU : ℚ)) * ((V q j : ℚ) / (sV : ℚ)) * ((W q k : ℚ) / (sW : ℚ)))
      = (∑ q : Fin r, (U q i : ℚ) * (V q j : ℚ) * (W q k : ℚ)) /
          ((sU : ℚ) * (sV : ℚ) * (sW : ℚ)) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro q _
          ring
    _ = ((sU : ℚ) * (sV : ℚ) * (sW : ℚ) * (T i j k : ℚ)) /
          ((sU : ℚ) * (sV : ℚ) * (sW : ℚ)) := by rw [hCast]
    _ = (T i j k : ℚ) := by
          have hProd : (sU : ℚ) * (sV : ℚ) * (sW : ℚ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero hsUQ hsVQ) hsWQ
          exact mul_div_cancel_left₀ (T i j k : ℚ) hProd

/--
**Universal Non-Commutative `ℚ`-Algebra Lifting Lemma**:
Every exact rational bilinear scheme `(U, V, W)` lifts identically to arbitrary non-commuting
elements of any `ℚ`-algebra `S` (such as `Matrix (Fin m) (Fin m) F` over a characteristic-zero field).
-/
theorem ratScheme_lifts_to_q_algebra {r nU nV nW : ℕ}
    {U : Fin r → Fin nU → ℚ} {V : Fin r → Fin nV → ℚ} {W : Fin r → Fin nW → ℚ}
    {T : Fin nU → Fin nV → Fin nW → ℚ}
    (hT : IsExactRatScheme U V W T)
    {S : Type*} [Ring S] [Algebra ℚ S] (A : Fin nU → S) (B : Fin nV → S) (k : Fin nW) :
    (∑ q : Fin r, W q k • ((∑ i : Fin nU, U q i • A i) * (∑ j : Fin nV, V q j • B j))) =
      ∑ i : Fin nU, ∑ j : Fin nV, T i j k • (A i * B j) := by
  classical
  have smul_mul_three : ∀ (u v w : ℚ) (a b : S),
      w • ((u • a) * (v • b)) = (u * v * w) • (a * b) := by
    intro u v w a b
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_smul]
    congr 1
    ring
  have expand_term : ∀ q : Fin r,
      W q k • ((∑ i : Fin nU, U q i • A i) * (∑ j : Fin nV, V q j • B j)) =
        ∑ i : Fin nU, ∑ j : Fin nV, (U q i * V q j * W q k) • (A i * B j) := by
    intro q
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.smul_sum, smul_mul_three]
  simp_rw [expand_term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul, hT i j k]

end StmmBlockRecursion
