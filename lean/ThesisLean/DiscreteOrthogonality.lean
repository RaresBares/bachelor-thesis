/-
Lemma (Discrete Orthogonality), proofs/19_DiscreteOrthogonality.tex,
label `lem:DiscreteOrthogonality`.

Let `n ∈ ℕ` and `φ_k = 2πk/n` for `k ∈ {0, …, n-1}`.  Then, for every `p ∈ ℤ`,
  `∑_{k=0}^{n-1} e^{i p φ_k} = n` if `p` is a multiple of `n`, and `0` otherwise.
Moreover, for every trigonometric polynomial `g` of degree at most `n-1`
(Definition (Trigonometric Polynomial), label `def:TrigonometricPolynomial`),
  `(2π/n) ∑_{k=0}^{n-1} g(φ_k) = ∫_0^{2π} g(φ) dφ`.

The first part is `sum_exp_equispaced` of `ThesisLean.AzimuthExactness`.
-/
import ThesisLean.AzimuthExactness

open Complex Finset MeasureTheory intervalIntegral

namespace Thesis

/-- Definition (Trigonometric Polynomial), `def:TrigonometricPolynomial`: `g : ℝ → ℂ` is a
trigonometric polynomial of degree at most `d` if there are coefficients `g_p ∈ ℂ` with
`g(φ) = ∑_{p=-d}^{d} g_p e^{i p φ}` for every `φ ∈ ℝ`. -/
def IsTrigPoly (d : ℕ) (g : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ φ : ℝ, g φ = ∑ p ∈ Icc (-(d : ℤ)) d, c p * exp (I * p * φ)

/-- Lemma (Discrete Orthogonality). -/
theorem discreteOrthogonality (n : ℕ) (hn : 0 < n) :
    (∀ p : ℤ, ∑ k ∈ range n, exp (I * p * azimuth n k) =
      if (n : ℤ) ∣ p then (n : ℂ) else 0) ∧
    (∀ (d : ℕ) (g : ℝ → ℂ), d ≤ n - 1 → IsTrigPoly d g →
      (2 * Real.pi / n : ℂ) * ∑ k ∈ range n, g (azimuth n k) =
        ∫ φ in (0 : ℝ)..2 * Real.pi, g φ) := by
  refine ⟨sum_exp_equispaced n hn, ?_⟩
  rintro d g hd ⟨c, hg⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : (0 : ℤ) ∈ Icc (-(d : ℤ)) d := by simp
  -- The only multiple of `n` among the frequencies `p ∈ {-d, …, d}` is `p = 0`.
  have hmult : ∀ p ∈ Icc (-(d : ℤ)) d, (n : ℤ) ∣ p → p = 0 := by
    rintro p hp ⟨m, rfl⟩
    rw [mem_Icc] at hp
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · exfalso
      have : (n : ℤ) ≤ |(n : ℤ) * m| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm)
      rcases abs_cases ((n : ℤ) * m) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  -- Weighted sum: `(2π/n) ∑_k g(φ_k) = 2π g_0`.
  have hsum : (2 * Real.pi / n : ℂ) * ∑ k ∈ range n, g (azimuth n k) = 2 * Real.pi * c 0 := by
    simp_rw [hg]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_exp_equispaced n hn]
    rw [sum_eq_single (0 : ℤ)]
    · simp; field_simp
    · intro p hp hp0
      have : ¬ (n : ℤ) ∣ p := fun h => hp0 (hmult p hp h)
      simp [this]
    · intro h; exact absurd h0 h
  -- Integral: `∫_0^{2π} g(φ) dφ = 2π g_0`.
  have hint : ∫ φ in (0 : ℝ)..2 * Real.pi, g φ = 2 * Real.pi * c 0 := by
    simp_rw [hg]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_exp_azimuth]
      rw [sum_eq_single (0 : ℤ)]
      · simp; ring
      · intro p _ hp0; simp [hp0]
      · intro h; exact absurd h0 h
    · intro p _
      apply Continuous.intervalIntegrable
      fun_prop
  rw [hsum, hint]

end Thesis
