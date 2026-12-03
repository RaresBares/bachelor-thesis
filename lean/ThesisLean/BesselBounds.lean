/-
Lemma (Bounds for Spherical Bessel Functions), proofs/09_SingularValueBoundsFF.tex,
label `lem:BesselBounds`; proof in proofs/appendix/09_SingularValueBoundsFF.tex.

Let `x ∈ ℝ_{>0}`.  Then the following three bounds hold.
  (i)   For every `ℓ ∈ ℕ₀`, `|j_ℓ(x)| ≤ x^ℓ / (2ℓ+1)!!`.
  (ii)  For every `ℓ ∈ ℕ₀` with `x² ≤ 2ℓ+3`, `j_ℓ(x) ≥ (1/2) x^ℓ / (2ℓ+1)!!`.
  (iii) For every `ℓ ∈ ℕ`, `|(x j_ℓ)'(x)| ≤ (3/2) x^ℓ / (2ℓ-1)!!`.

The spherical Bessel functions `j_ℓ` and the Bessel functions `J_ν` are not part of Mathlib.
They are arbitrary functions `j : ℕ → ℝ → ℝ` and `J : ℝ → ℝ → ℝ`, and exactly the facts
cited in the thesis proof are assumed:
* Olver et al. (10.47.3): `j_ℓ(x) = √(π/(2x)) J_{ℓ+1/2}(x)` for `x > 0`;
* Olver et al. (10.14.4): `|J_ν(x)| ≤ (x/2)^ν / Γ(ν+1)` for `ν ≥ 0`, `x > 0`;
* Olver et al. (10.53.1): `j_ℓ(x) = x^ℓ ∑ₙ (-x²/2)ⁿ / (n! (2ℓ+2n+1)!!)` for `x > 0`;
* Lemma (Recurrence Relation for the Derivatives), (eq:xf_derivative):
  `(x j_ℓ)'(x) = x j_{ℓ-1}(x) - ℓ j_ℓ(x)` for `ℓ ≥ 1`, `x > 0`.
The Gamma values (Olver et al. (5.5.1), (5.4.6)) are taken from Mathlib
(`Real.Gamma_nat_add_one_add_half`, proved there from `Γ(t+1) = tΓ(t)` and `Γ(1/2) = √π`).
-/
import ThesisLean.Common

open Nat Finset Filter Topology Real

namespace Thesis

/-- Part (i): `|j_ℓ(x)| ≤ x^ℓ / (2ℓ+1)!!`. -/
theorem besselBound (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    |j ℓ x| ≤ x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ) := by
  rw [hjJ ℓ x hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  -- `Γ(ℓ + 3/2) = √π (2ℓ+1)!! / 2^(ℓ+1)`.
  have hG : Real.Gamma ((ℓ : ℝ) + 1 / 2 + 1) = ((2 * ℓ + 1 : ℕ)‼ : ℝ) * √π / 2 ^ (ℓ + 1) := by
    rw [show (ℓ : ℝ) + 1 / 2 + 1 = ℓ + 1 + 1 / 2 by ring]
    exact Real.Gamma_nat_add_one_add_half ℓ
  have hpow : (x / 2) ^ ((ℓ : ℝ) + 1 / 2) = (x / 2) ^ ℓ * √(x / 2) := by
    rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hs : √(π / (2 * x)) * √(x / 2) = √π / 2 := by
    rw [← Real.sqrt_mul (by positivity), show π / (2 * x) * (x / 2) = π / 2 ^ 2 by
      field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hD : (0 : ℝ) < ((2 * ℓ + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  calc √(π / (2 * x)) * |J ((ℓ : ℝ) + 1 / 2) x|
      ≤ √(π / (2 * x)) * ((x / 2) ^ ((ℓ : ℝ) + 1 / 2) / Real.Gamma ((ℓ : ℝ) + 1 / 2 + 1)) :=
        mul_le_mul_of_nonneg_left (hJ _ _ (by positivity) hx) (Real.sqrt_nonneg _)
    _ = (√(π / (2 * x)) * √(x / 2)) * (x / 2) ^ ℓ * 2 ^ (ℓ + 1)
          / (((2 * ℓ + 1 : ℕ)‼ : ℝ) * √π) := by
        rw [hG, hpow]; field_simp
    _ = x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ) := by
        rw [hs, div_pow]; field_simp; ring

/-- Part (ii): `j_ℓ(x) ≥ (1/2) x^ℓ / (2ℓ+1)!!` for `x² ≤ 2ℓ+3`. -/
theorem besselLower (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (ℓ : ℕ) {x : ℝ} (hx : 0 < x) (hxℓ : x ^ 2 ≤ 2 * ℓ + 3) :
    1 / 2 * (x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ)) ≤ j ℓ x := by
  -- The absolute values of the terms.
  set f : ℕ → ℝ := fun n => (x ^ 2 / 2) ^ n / ((n ! : ℝ) * ((2 * ℓ + 2 * n + 1)‼ : ℝ)) with hf
  have hterm : ∀ n, besselTerm ℓ x n = (-1) ^ n * f n := by
    intro n
    show (-(x ^ 2 / 2)) ^ n / ((n ! : ℝ) * ((2 * ℓ + 2 * n + 1)‼ : ℝ)) = _
    rw [neg_pow, mul_div_assoc]
  have hfnn : ∀ n, 0 ≤ f n := fun n => by positivity
  -- Summability, by comparison with `(x²/2)ⁿ / n!`.
  have hsum : Summable f := by
    refine Summable.of_nonneg_of_le hfnn (fun n => ?_) (Real.summable_pow_div_factorial (x ^ 2 / 2))
    have h1 : (1 : ℝ) ≤ ((2 * ℓ + 2 * n + 1)‼ : ℕ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) h1)
  have hsum' : Summable (fun n => besselTerm ℓ x n) := by
    refine Summable.of_norm_bounded hsum (fun n => ?_)
    rw [hterm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (hfnn n)]
  have hfl : Tendsto (fun n => ∑ i ∈ range n, (-1) ^ i * f i) atTop
      (𝓝 (∑' n, besselTerm ℓ x n)) := by
    simpa only [hterm] using hsum'.hasSum.tendsto_sum_nat
  -- The ratio of consecutive terms is at most `1`, so the terms decrease.
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le (fun n => ?_)
    have hd : (2 * ℓ + 2 * (n + 1) + 1)‼ = (2 * ℓ + 2 * n + 1 + 2) * (2 * ℓ + 2 * n + 1)‼ := by
      rw [show 2 * ℓ + 2 * (n + 1) + 1 = 2 * ℓ + 2 * n + 1 + 2 by ring]
      exact Nat.doubleFactorial_add_two _
    have key : x ^ 2 / 2 ≤ ((n : ℝ) + 1) * (2 * ℓ + 2 * n + 1 + 2) := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    have hD : (0 : ℝ) < ((2 * ℓ + 2 * n + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
    calc f (n + 1)
        = f n * ((x ^ 2 / 2) / (((n : ℝ) + 1) * (2 * ℓ + 2 * n + 1 + 2))) := by
          simp only [hf]; rw [hd, Nat.factorial_succ]; push_cast; field_simp; ring
      _ ≤ f n * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr key) (hfnn n)
      _ = f n := mul_one _
  -- The sum is at least the sum of the first two terms.
  have h2 := hanti.alternating_series_le_tendsto hfl 1
  rw [show 2 * 1 = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one] at h2
  have hd1 : (2 * ℓ + 2 * 1 + 1)‼ = (2 * ℓ + 1 + 2) * (2 * ℓ + 1)‼ := by
    rw [show 2 * ℓ + 2 * 1 + 1 = 2 * ℓ + 1 + 2 by ring]
    exact Nat.doubleFactorial_add_two _
  have hD : (0 : ℝ) < ((2 * ℓ + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hf0 : f 0 = 1 / ((2 * ℓ + 1)‼ : ℝ) := by simp [hf]
  have hf1 : f 1 = (x ^ 2 / 2) / ((2 * ℓ + 3 : ℝ) * ((2 * ℓ + 1)‼ : ℝ)) := by
    simp only [hf]; rw [hd1]; push_cast; ring
  -- `f 0 - f 1 ≥ (1/2) f 0`, by the hypothesis `x² ≤ 2ℓ+3`.
  have hlow : 1 / 2 * (1 / ((2 * ℓ + 1)‼ : ℝ)) ≤ f 0 - f 1 := by
    rw [hf0, hf1]
    have h3 : (0 : ℝ) < 2 * ℓ + 3 := by positivity
    rw [show (x ^ 2 / 2) / ((2 * ℓ + 3 : ℝ) * ((2 * ℓ + 1)‼ : ℝ))
        = (x ^ 2 / (2 * ℓ + 3)) * (1 / 2 * (1 / ((2 * ℓ + 1)‼ : ℝ))) by field_simp]
    have : x ^ 2 / (2 * ℓ + 3) ≤ 1 := (div_le_one h3).mpr hxℓ
    have hp : 0 ≤ 1 / 2 * (1 / ((2 * ℓ + 1)‼ : ℝ)) := by positivity
    nlinarith
  have h2' : f 0 - f 1 ≤ ∑' n, besselTerm ℓ x n := by
    simpa [sub_eq_add_neg] using h2
  rw [hser ℓ x hx]
  calc 1 / 2 * (x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ))
      = x ^ ℓ * (1 / 2 * (1 / ((2 * ℓ + 1)‼ : ℝ))) := by ring
    _ ≤ x ^ ℓ * ∑' n, besselTerm ℓ x n :=
        mul_le_mul_of_nonneg_left (hlow.trans h2') (by positivity)

/-- Part (iii): `|(x j_ℓ)'(x)| ≤ (3/2) x^ℓ / (2ℓ-1)!!` for `ℓ ≥ 1`. -/
theorem besselDerivBound (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    |deriv (fun t => t * j ℓ t) x| ≤ 3 / 2 * (x ^ ℓ / ((2 * ℓ - 1)‼ : ℝ)) := by
  rw [(hrec ℓ hℓ x hx).deriv]
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have h0 := besselBound j J hjJ hJ m hx
  have h1 := besselBound j J hjJ hJ (m + 1) hx
  have hd : (2 * (m + 1) + 1)‼ = (2 * m + 1 + 2) * (2 * m + 1)‼ := by
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring]
    exact Nat.doubleFactorial_add_two _
  rw [hd] at h1
  push_cast at h1 ⊢
  have hD : (0 : ℝ) < ((2 * m + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  set D : ℝ := (((2 * m + 1)‼ : ℕ) : ℝ) with hDdef
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  -- Triangle inequality and part (i) for the degrees `m` and `m + 1`.
  calc |x * j m x - ((m : ℝ) + 1) * j (m + 1) x|
      ≤ x * |j m x| + ((m : ℝ) + 1) * |j (m + 1) x| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    _ ≤ x * (x ^ m / D) + ((m : ℝ) + 1) * (x ^ (m + 1) / ((2 * m + 1 + 2) * D)) := by
        gcongr
    _ = x ^ (m + 1) / D * (1 + ((m : ℝ) + 1) / (2 * m + 1 + 2)) := by
        field_simp; ring
    _ ≤ x ^ (m + 1) / D * (3 / 2) := by
        gcongr
        have : ((m : ℝ) + 1) / (2 * m + 1 + 2) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
    _ = 3 / 2 * (x ^ (m + 1) / D) := by ring

/-- Lemma (Bounds for Spherical Bessel Functions), `lem:BesselBounds`: parts (i), (ii), (iii). -/
theorem besselBounds (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {x : ℝ} (hx : 0 < x) :
    (∀ ℓ : ℕ, |j ℓ x| ≤ x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ)) ∧
    (∀ ℓ : ℕ, x ^ 2 ≤ 2 * ℓ + 3 → 1 / 2 * (x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ)) ≤ j ℓ x) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      |deriv (fun t => t * j ℓ t) x| ≤ 3 / 2 * (x ^ ℓ / ((2 * ℓ - 1)‼ : ℝ))) :=
  ⟨fun ℓ => besselBound j J hjJ hJ ℓ hx,
   fun ℓ h => besselLower j hser ℓ hx h,
   fun ℓ h => besselDerivBound j J hjJ hJ hrec ℓ h hx⟩

end Thesis
