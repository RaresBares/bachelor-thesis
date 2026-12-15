/-
Lemma (Exactness in the Azimuth), proofs/21_SphereQuadrature.tex,
label `lem:AzimuthExactness`.

Let `L, n ∈ ℕ` and `φ_j^(n) = 2πj/n` for `j ∈ {0, …, n-1}`.  Then
  `(2π/n) ∑_{j=0}^{n-1} e^{i p φ_j^(n)} = ∫_0^{2π} e^{i p φ} dφ`
holds for every `p ∈ ℤ` with `|p| ≤ 2L` if and only if `n ≥ 2L + 1`.
In particular, for `n = 2L + 1` both sides are equal to `2π δ_{p0}`.

The proof uses the first part of Lemma (Discrete Orthogonality),
`lem:DiscreteOrthogonality`, which is proved below as `sum_exp_equispaced`.
-/
import ThesisLean.Common

open Complex Finset MeasureTheory intervalIntegral

namespace Thesis

/-- The equispaced azimuths `φ_j^(n) = 2πj/n`. -/
noncomputable def azimuth (n j : ℕ) : ℝ := 2 * Real.pi * j / n

/-- Discrete orthogonality (first part of `lem:DiscreteOrthogonality`):
`∑_{j=0}^{n-1} e^{i p φ_j} = n` if `n ∣ p` and `0` otherwise. -/
theorem sum_exp_equispaced (n : ℕ) (hn : 0 < n) (p : ℤ) :
    ∑ j ∈ range n, exp (I * p * azimuth n j) = if (n : ℤ) ∣ p then (n : ℂ) else 0 := by
  set ω : ℂ := exp (2 * Real.pi * I * p / n) with hω
  have hterm : ∀ j : ℕ, exp (I * p * azimuth n j) = ω ^ j := by
    intro j
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    simp only [azimuth]
    push_cast
    field_simp
  simp_rw [hterm]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  -- `ω = 1` if and only if `n ∣ p`.
  have hω1 : ω = 1 ↔ (n : ℤ) ∣ p := by
    rw [hω, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have : (p : ℂ) = n * m := by
        have e : (2 * Real.pi * I : ℂ) * p = (2 * Real.pi * I) * (n * m) := by
          rw [div_eq_iff hn'] at hm; linear_combination hm
        exact mul_left_cancel₀ h2 e
      exact_mod_cast this
    · rintro ⟨m, rfl⟩
      exact ⟨m, by push_cast; field_simp⟩
  split_ifs with hdiv
  · rw [hω1.mpr hdiv]; simp
  · have hne : ω ≠ 1 := fun h => hdiv (hω1.mp h)
    have hωn : ω ^ n = 1 := by
      rw [hω, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨p, by field_simp⟩
    rw [geom_sum_eq hne, hωn, sub_self, zero_div]

/-- The integral `∫_0^{2π} e^{i p φ} dφ = 2π δ_{p0}`. -/
theorem integral_exp_azimuth (p : ℤ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, exp (I * p * φ) = if p = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hp
  · subst hp; simp
  · have hc : (I * p : ℂ) ≠ 0 := by simp [I_ne_zero, hp]
    rw [integral_exp_mul_complex hc]
    have : exp (I * p * (2 * Real.pi)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨p, by push_cast; ring⟩
    simp [this]

/-- Lemma (Exactness in the Azimuth). -/
theorem azimuthExactness (L n : ℕ) (hn : 0 < n) :
    (∀ p : ℤ, |p| ≤ 2 * L →
      (2 * Real.pi / n : ℂ) * ∑ j ∈ range n, exp (I * p * azimuth n j) =
        ∫ φ in (0 : ℝ)..2 * Real.pi, exp (I * p * φ)) ↔ 2 * L + 1 ≤ n := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  -- Both sides as functions of `p`.
  have hboth : ∀ p : ℤ,
      ((2 * Real.pi / n : ℂ) * ∑ j ∈ range n, exp (I * p * azimuth n j) =
        ∫ φ in (0 : ℝ)..2 * Real.pi, exp (I * p * φ)) ↔ ((n : ℤ) ∣ p ↔ p = 0) := by
    intro p
    rw [sum_exp_equispaced n hn p, integral_exp_azimuth p]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
    by_cases hd : (n : ℤ) ∣ p <;> by_cases hp : p = 0 <;> simp [hd, hp, hn', hpi]
  simp_rw [hboth]
  constructor
  · -- If `n ≤ 2L`, then `p = n` is a nonzero multiple of `n` with `|p| ≤ 2L`.
    intro h
    by_contra hlt
    rw [not_le] at hlt
    have := (h n (by rw [abs_of_nonneg (by positivity)]; omega)).mp dvd_rfl
    omega
  · -- If `n ≥ 2L + 1`, then `0` is the only multiple of `n` with `|p| ≤ 2L`.
    intro hn2 p hp
    constructor
    · rintro ⟨m, rfl⟩
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · exfalso
        have : (n : ℤ) ≤ |(n : ℤ) * m| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm)
        omega
    · rintro rfl; exact dvd_zero _

/-- The azimuths of the sampling points (`n = 2L + 1`): both sides equal `2π δ_{p0}`. -/
theorem azimuthExactness_sampling (L : ℕ) (p : ℤ) (hp : |p| ≤ 2 * L) :
    (2 * Real.pi / (2 * L + 1 : ℕ) : ℂ) *
        ∑ k ∈ range (2 * L + 1), exp (I * p * azimuth (2 * L + 1) k) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, exp (I * p * φ) ∧
    ∫ φ in (0 : ℝ)..2 * Real.pi, exp (I * p * φ) = if p = 0 then (2 * Real.pi : ℂ) else 0 :=
  ⟨(azimuthExactness L (2 * L + 1) (by omega)).mpr le_rfl p hp, integral_exp_azimuth p⟩

end Thesis
