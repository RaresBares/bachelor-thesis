/-
Proposition (Bounds for the Far-Field Singular Values), proofs/09_SingularValueBoundsFF.tex,
label `prop:FFSingularValueBounds`; proof in proofs/appendix/09_SingularValueBoundsFF.tex.

Let `a ∈ ℝ_{>0}` be the radius, let `k, Z ∈ ℝ_{>0}` be the wavenumber and the wave impedance,
and let `ℓ ∈ ℕ`.  Then the following three statements hold.
  (i)   The norms of the regular multipoles `M^reg_ℓm` and `N^reg_ℓm` satisfy
          `‖M^reg_ℓ‖² ≤ k^(2ℓ) a^(2ℓ+3) / ((2ℓ+3) ((2ℓ+1)!!)²)`,          (`eq:MregNormBound`)
          `‖N^reg_ℓ‖² ≤ 5/(2k²) · k^(2ℓ) a^(2ℓ+1) / ((2ℓ+1) ((2ℓ-1)!!)²)`. (`eq:NregNormBound`)
  (ii)  If `(ka)² ≤ 2ℓ+3`, then
          `‖M^reg_ℓ‖² ≥ 1/4 · k^(2ℓ) a^(2ℓ+3) / ((2ℓ+3) ((2ℓ+1)!!)²)`.   (`eq:MregNormLower`)
  (iii) The singular values of the far-field operator satisfy         (`eq:FFSVBound`)
          `σ^TE_ℓ ≤ k √Z a^(3/2) (ka)^ℓ / ((2ℓ+1)!! √(2ℓ+3))`,
          `σ^TM_ℓ ≤ √(5Za / (2(2ℓ+1))) (ka)^ℓ / (2ℓ-1)!!`.

Corollary (Geometric Decay of the Far-Field Singular Values), same file,
label `cor:FFSingularValuesGeometric`.

Let `a, k, Z` be as above and let `q ∈ ℝ` with `0 < q < 1`.  Then there exists a constant
`C_q ∈ ℝ_{>0}` such that, for every `ℓ ∈ ℕ`,
  `σ^TE_ℓ ≤ C_q q^ℓ` and `σ^TM_ℓ ≤ C_q q^ℓ`.                          (`eq:FFSVGeometric`)
In particular, `σ^TE_ℓ ∈ O(q^ℓ)` and `σ^TM_ℓ ∈ O(q^ℓ)` for `ℓ → ∞`.   (`eq:FFSVGeometricO`)

The spherical Bessel functions are arbitrary functions `j : ℕ → ℝ → ℝ` (and `J : ℝ → ℝ → ℝ`
the Bessel functions), as in `ThesisLean/BesselBounds.lean`.  The bounds of Lemma (Bounds for
Spherical Bessel Functions), `lem:BesselBounds`, are taken from that file
(`besselBound`, `besselLower`, `besselDerivBound`), so the Lean statements carry exactly its
hypotheses:
* Olver et al. (10.47.3): `j_ℓ(x) = √(π/(2x)) J_{ℓ+1/2}(x)` for `x > 0`;
* Olver et al. (10.14.4): `|J_ν(x)| ≤ (x/2)^ν / Γ(ν+1)` for `ν ≥ 0`, `x > 0`;
* Olver et al. (10.53.1): `j_ℓ(x) = x^ℓ ∑ₙ (-x²/2)ⁿ / (n! (2ℓ+2n+1)!!)` for `x > 0`;
* `eq:xf_derivative` of Lemma (Recurrence Relation for the Derivatives), `lem:BesselRecurrence`:
  `(x j_ℓ)'(x) = x j_{ℓ-1}(x) - ℓ j_ℓ(x)` for `ℓ ≥ 1`, `x > 0`.
The results of other thesis statements that the proofs cite and that are not formalized are
assumed for the norms `normM ℓ = ‖M^reg_ℓ‖_J`, `normN ℓ = ‖N^reg_ℓ‖_J : ℝ` and the singular values
`σTE ℓ = σ^TE_ℓ`, `σTM ℓ = σ^TM_ℓ : ℝ`, for every `ℓ ≥ 1`:
* Lemma (Norms of the Multipoles), `lem:MultipoleNorms`, (`eq:norm_M_reg`):
  `‖M^reg_ℓ‖² = ∫₀^a j_ℓ(kr)² r² dr`;
* Lemma (Norms of the Multipoles), `lem:MultipoleNorms`, (`eq:norm_N_reg`):
  `‖N^reg_ℓ‖² = 1/k² ∫₀^a [ (d/dr [r j_ℓ(kr)])² + ℓ(ℓ+1) j_ℓ(kr)² ] dr`;
* Theorem (Singular Value Decomposition of the Far-Field Operator), `thm:FFSingularValues`,
  (`eq:FF_sv_TE`, `eq:FF_sv_TM`): `σ^TE_ℓ = k √Z ‖M^reg_ℓ‖`, `σ^TM_ℓ = k √Z ‖N^reg_ℓ‖`.
No nonnegativity of the norms, no integrability and no continuity is assumed: the integral
estimates are proved with Mathlib's interval integral.  The continuity of `j_ℓ` on `(0, ∞)`,
which the lower bound (ii) needs for the integrability of `j_ℓ(kr)² r²`, follows from the
differentiability of `x ↦ x j_ℓ(x)` in `eq:xf_derivative`.  If an integrand of the upper
bounds is not integrable, its Lean integral is `0` and the upper bound holds trivially.
The double factorial `(2ℓ-1)!!` is `(2 * ℓ - 1)‼` in `ℕ`, and `a^(3/2)` is the real power
`a ^ (3/2 : ℝ)`.
-/
import ThesisLean.BesselBounds

open Nat Real MeasureTheory Filter Topology Asymptotics Set

namespace Thesis

namespace FFSVBounds

/-- `(2ℓ+1)!! = (2ℓ+1) (2ℓ-1)!!` for `ℓ ≥ 1` (`eq:DoubleFactorialStepUp`). -/
theorem dfac_step_up (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (((2 * ℓ + 1)‼ : ℕ) : ℝ) = (2 * ℓ + 1) * (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.doubleFactorial_add_two,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  push_cast; ring

/-- `ℓ! ≤ (2ℓ-1)!!` (`eq:DoubleFactorialFactors`): the `i`-th factor `2i-1` of `(2ℓ-1)!!` is at
least the `i`-th factor `i` of `ℓ!`. -/
theorem factorial_le_dfac : ∀ ℓ : ℕ, ℓ ! ≤ (2 * ℓ - 1)‼
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      Nat.doubleFactorial_add_one]
    exact Nat.mul_le_mul (by omega) (factorial_le_dfac m)


/-- `(2ℓ-1)!! ≤ (2ℓ+1)!!` for `ℓ ≥ 1` (first step of `eq:DoubleFactorialLower`). -/
theorem dfac_le_dfac (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (((2 * ℓ - 1)‼ : ℕ) : ℝ) ≤ (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by
  rw [dfac_step_up ℓ hℓ]
  have : (0 : ℝ) ≤ (((2 * ℓ - 1)‼ : ℕ) : ℝ) := Nat.cast_nonneg _
  have : (1 : ℝ) ≤ 2 * ℓ + 1 := by have : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg; linarith
  nlinarith

/-- `t^ℓ / ℓ! ≤ q^ℓ e^(t/q)` (`eq:ExponentialSeriesBound`), since every term of the exponential
series of `t/q` is nonnegative. -/
theorem pow_div_factorial_le_geom {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (ℓ : ℕ) :
    t ^ ℓ / (ℓ ! : ℝ) ≤ q ^ ℓ * Real.exp (t / q) := by
  have h := Real.pow_div_factorial_le_exp (t / q) (div_nonneg ht hq.le) ℓ
  have hf : (0 : ℝ) < ℓ ! := by exact_mod_cast Nat.factorial_pos ℓ
  calc t ^ ℓ / (ℓ ! : ℝ) = q ^ ℓ * ((t / q) ^ ℓ / ℓ !) := by
        rw [div_pow]; field_simp
    _ ≤ q ^ ℓ * Real.exp (t / q) := mul_le_mul_of_nonneg_left h (by positivity)

/-- The integral of the polynomial bounds:
`∫₀^a (kr)^(2ℓ) r^n dr = k^(2ℓ) a^(2ℓ+n+1) / (2ℓ+n+1)`. -/
theorem integral_poly (k a : ℝ) (ℓ n : ℕ) :
    ∫ r in (0 : ℝ)..a, (k * r) ^ (2 * ℓ) * r ^ n
      = k ^ (2 * ℓ) * (a ^ (2 * ℓ + n + 1) / (2 * ℓ + n + 1)) := by
  have h : (fun r : ℝ => (k * r) ^ (2 * ℓ) * r ^ n)
      = fun r => k ^ (2 * ℓ) * r ^ (2 * ℓ + n) := by
    funext r; rw [mul_pow, pow_add]; ring
  rw [h, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  rw [zero_pow (by omega), sub_zero]

/-- The radial derivative (`eq:RadialDerivative`): `d/dr [r j_ℓ(kr)] = (x j_ℓ)'(x)` at `x = kr`. -/
theorem radial_deriv (j : ℕ → ℝ → ℝ)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (fun s => s * j ℓ (k * s)) r = deriv (fun t => t * j ℓ t) (k * r) := by
  have hg := hrec ℓ hℓ (k * r) (by positivity)
  have hlin : HasDerivAt (fun s : ℝ => k * s) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hcomp := (hg.comp r hlin).const_mul (1 / k)
  have hfun : (fun s => s * j ℓ (k * s))
      = fun s => 1 / k * ((fun t => t * j ℓ t) ∘ (fun s => k * s)) s := by
    funext s; simp only [Function.comp]; field_simp
  rw [hfun, hcomp.deriv, hg.deriv]
  field_simp

/-- The functions `j_ℓ`, `ℓ ≥ 1`, are continuous on `(0, ∞)`, since `x ↦ x j_ℓ(x)` is
differentiable there by `eq:xf_derivative`. -/
theorem continuousAt_j (j : ℕ → ℝ → ℝ)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) : ContinuousAt (j ℓ) x := by
  have h1 : ContinuousAt (fun t => t * j ℓ t / t) x :=
    (hrec ℓ hℓ x hx).continuousAt.div continuousAt_id hx.ne'
  refine h1.congr ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  field_simp

/-- Pointwise form of `eq:BesselBound` in the integrand of `eq:norm_M_reg`:
`j_ℓ(kr)² r² ≤ (kr)^(2ℓ) r² / ((2ℓ+1)!!)²`. -/
theorem integrandM_le (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (ℓ : ℕ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    j ℓ (k * r) ^ 2 * r ^ 2
      ≤ 1 / ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2 * ((k * r) ^ (2 * ℓ) * r ^ 2) := by
  have hb := besselBound j J hjJ hJ ℓ (by positivity : 0 < k * r)
  have hsq : j ℓ (k * r) ^ 2 ≤ ((k * r) ^ ℓ / ((2 * ℓ + 1)‼ : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc j ℓ (k * r) ^ 2 * r ^ 2
      ≤ ((k * r) ^ ℓ / ((2 * ℓ + 1)‼ : ℝ)) ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by rw [div_pow, ← pow_mul, mul_comm ℓ 2]; ring

/-- Pointwise form of `eq:NregIntegrandBound`: the integrand of `eq:norm_N_reg` is at most
`5/2 (kr)^(2ℓ) / ((2ℓ-1)!!)²`. -/
theorem integrandN_le (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2
      ≤ 5 / 2 / ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 * (k * r) ^ (2 * ℓ) := by
  have hx : 0 < k * r := by positivity
  have hD'pos : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  -- First term (`eq:NregFirstTerm`).
  have h1 : deriv (fun s => s * j ℓ (k * s)) r ^ 2
      ≤ 9 / 4 * ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 := by
    rw [radial_deriv j hrec ℓ hℓ hk hr, ← sq_abs]
    have hb := besselDerivBound j J hjJ hJ hrec ℓ hℓ hx
    calc |deriv (fun t => t * j ℓ t) (k * r)| ^ 2
        ≤ (3 / 2 * ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = 9 / 4 * ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 := by ring
  -- Second term (`eq:NregSecondTerm`), by `eq:DoubleFactorialStepUp` and `eq:DegreeInequality`.
  have h2 : (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2
      ≤ 1 / 4 * ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 := by
    have hb := besselBound j J hjJ hJ ℓ hx
    rw [dfac_step_up ℓ hℓ] at hb
    have hl : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
    have hsq : j ℓ (k * r) ^ 2
        ≤ ((k * r) ^ ℓ / ((2 * ℓ + 1) * (((2 * ℓ - 1)‼ : ℕ) : ℝ))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hsq' : j ℓ (k * r) ^ 2 * (2 * ℓ + 1) ^ 2
        ≤ ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 := by
      have : ((k * r) ^ ℓ / ((2 * ℓ + 1) * (((2 * ℓ - 1)‼ : ℕ) : ℝ))) ^ 2 * (2 * ℓ + 1) ^ 2
          = ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 := by
        field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have hdeg : 4 * ((ℓ : ℝ) * (ℓ + 1)) ≤ (2 * ℓ + 1) ^ 2 := by nlinarith
    have hj2 : 0 ≤ j ℓ (k * r) ^ 2 := sq_nonneg _
    nlinarith
  have hxu : 5 / 2 / ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 * (k * r) ^ (2 * ℓ)
      = 5 / 2 * ((k * r) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm ℓ 2]; ring
  rw [hxu]
  linarith

/-- `a^(3/2) = a √a`. -/
theorem rpow_three_halves_eq_mul_sqrt {a : ℝ} (ha : 0 < a) : a ^ ((3 : ℝ) / 2) = a * √a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    Real.sqrt_eq_rpow]

end FFSVBounds

open FFSVBounds

/-- Part (i), magnetic multipoles (`eq:MregNormBound`). -/
theorem ffNormM_sq_le (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (ℓ : ℕ) (normM : ℝ)
    (hM : normM ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2) :
    normM ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3)
      / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2) := by
  have hD : (0 : ℝ) < (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  rw [hM]
  by_cases hi : IntervalIntegrable (fun r => j ℓ (k * r) ^ 2 * r ^ 2) volume 0 a
  · calc ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2
        ≤ ∫ r in (0 : ℝ)..a,
            1 / ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2 * ((k * r) ^ (2 * ℓ) * r ^ 2) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo ha.le hi
            (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_)
          exact integrandM_le j J hjJ hJ ℓ hk hr.1
      _ = k ^ (2 * ℓ) * a ^ (2 * ℓ + 3)
            / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2) := by
          rw [intervalIntegral.integral_const_mul, integral_poly]
          push_cast
          field_simp
          ring
  · rw [intervalIntegral.integral_undef hi]
    positivity

/-- Part (i), electric multipoles (`eq:NregNormBound`). -/
theorem ffNormN_sq_le (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (normN : ℝ)
    (hN : normN ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2)) :
    normN ^ 2 ≤ 5 / (2 * k ^ 2) *
      (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2)) := by
  have hD : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  rw [hN]
  by_cases hi : IntervalIntegrable
      (fun r => deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2) volume 0 a
  · have hint : ∫ r in (0 : ℝ)..a,
          (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2)
        ≤ ∫ r in (0 : ℝ)..a,
          5 / 2 / ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 * ((k * r) ^ (2 * ℓ) * r ^ 0) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo ha.le hi
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_)
      rw [pow_zero, mul_one]
      exact integrandN_le j J hjJ hJ hrec ℓ hℓ hk hr.1
    rw [intervalIntegral.integral_const_mul, integral_poly] at hint
    simp only [add_zero, Nat.cast_zero] at hint
    calc 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
          (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2)
        ≤ 1 / k ^ 2 * (5 / 2 / ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2
            * (k ^ (2 * ℓ) * (a ^ (2 * ℓ + 1) / (2 * ℓ + 1)))) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by
          field_simp
  · rw [intervalIntegral.integral_undef hi, mul_zero]
    positivity

/-- Part (ii) (`eq:MregNormLower`). -/
theorem ffNormM_sq_lower (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (normM : ℝ)
    (hM : normM ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hka : (k * a) ^ 2 ≤ 2 * ℓ + 3) :
    1 / 4 * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2))
      ≤ normM ^ 2 := by
  have hD : (0 : ℝ) < (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  rw [hM]
  -- The integrand `j_ℓ(kr)² r²` is integrable: it is continuous on `(0, a]` and bounded there by
  -- the integrable function of `eq:BesselBound`.
  have hg : IntervalIntegrable
      (fun r : ℝ => 1 / ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2 * ((k * r) ^ (2 * ℓ) * r ^ 2)) volume 0 a :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi : IntervalIntegrable (fun r => j ℓ (k * r) ^ 2 * r ^ 2) volume 0 a := by
    refine hg.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le ha.le]
      refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
      have hjc : ContinuousAt (fun r => j ℓ (k * r)) r :=
        (continuousAt_j j hrec ℓ hℓ (by have := hr.1; positivity : 0 < k * r)).comp
          (f := fun r => k * r) (by fun_prop)
      exact ((hjc.pow 2).mul (continuousAt_id.pow 2)).continuousWithinAt
    · rw [Set.uIoc_of_le ha.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)]
      exact integrandM_le j J hjJ hJ ℓ hk hr.1
  calc 1 / 4 * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3)
        / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2))
      = ∫ r in (0 : ℝ)..a,
          1 / 4 / ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2 * ((k * r) ^ (2 * ℓ) * r ^ 2) := by
        rw [intervalIntegral.integral_const_mul, integral_poly]
        push_cast
        field_simp
        ring
    _ ≤ ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2 := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo ha.le
          (Continuous.intervalIntegrable (by fun_prop) _ _) hi (fun r hr => ?_)
        obtain ⟨hr, hra⟩ := hr
        have hx : 0 < k * r := by positivity
        -- `eq:BesselLowerApplicable`: `(kr)² ≤ (ka)² ≤ 2ℓ+3`.
        have hxa : (k * r) ^ 2 ≤ 2 * ℓ + 3 := by
          refine le_trans ?_ hka
          exact pow_le_pow_left₀ hx.le (mul_le_mul_of_nonneg_left hra.le hk.le) 2
        -- `eq:BesselLowerSquared`.
        have hlow := besselLower j hser ℓ hx hxa
        have hsq : (1 / 2 * ((k * r) ^ ℓ / ((2 * ℓ + 1)‼ : ℝ))) ^ 2 ≤ j ℓ (k * r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlow 2
        calc 1 / 4 / ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2 * ((k * r) ^ (2 * ℓ) * r ^ 2)
            = (1 / 2 * ((k * r) ^ ℓ / ((2 * ℓ + 1)‼ : ℝ))) ^ 2 * r ^ 2 := by
              rw [mul_comm 2 ℓ, pow_mul]; ring
          _ ≤ j ℓ (k * r) ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Part (iii), TE (`eq:FFSVBound`), for the absolute value. -/
theorem ffSVTE_abs_le (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    {a k Z : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (ℓ : ℕ) (normM σTE : ℝ)
    (hM : normM ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hTE : σTE = k * √Z * normM) :
    |σTE| ≤ k * √Z * a ^ ((3 : ℝ) / 2) * (k * a) ^ ℓ
      / ((((2 * ℓ + 1)‼ : ℕ) : ℝ) * √(2 * ℓ + 3)) := by
  have hD : (0 : ℝ) < (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hb := ffNormM_sq_le j J hjJ hJ ha hk ℓ normM hM
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [hTE, rpow_three_halves_eq_mul_sqrt ha]
  have h3 : (0 : ℝ) ≤ 2 * ℓ + 3 := by positivity
  calc (k * √Z * normM) ^ 2 = k ^ 2 * Z * normM ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hZ.le]
    _ ≤ k ^ 2 * Z * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3)
          / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
        simp only [div_pow, mul_pow, Real.sq_sqrt hZ.le, Real.sq_sqrt ha.le, Real.sq_sqrt h3]
        field_simp
        ring

/-- Part (iii), TM (`eq:FFSVBound`), for the absolute value. -/
theorem ffSVTM_abs_le (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k Z : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (normN σTM : ℝ)
    (hN : normN ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2))
    (hTM : σTM = k * √Z * normN) :
    |σTM| ≤ √(5 * Z * a / (2 * (2 * ℓ + 1))) * (k * a) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by
  have hD : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hb := ffNormN_sq_le j J hjJ hJ hrec ha hk ℓ hℓ normN hN
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [hTM]
  have h5 : (0 : ℝ) ≤ 5 * Z * a / (2 * (2 * ℓ + 1)) := by positivity
  calc (k * √Z * normN) ^ 2 = k ^ 2 * Z * normN ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hZ.le]
    _ ≤ k ^ 2 * Z * (5 / (2 * k ^ 2) * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1)
          / ((2 * ℓ + 1) * ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h5]
        field_simp
        ring

/-- **Proposition (Bounds for the Far-Field Singular Values)**, `prop:FFSingularValueBounds`.
Here `normM = ‖M^reg_ℓ‖_J`, `normN = ‖N^reg_ℓ‖_J` are given by `lem:MultipoleNorms`
(`eq:norm_M_reg`, `eq:norm_N_reg`) and `σTE = σ^TE_ℓ`, `σTM = σ^TM_ℓ` by `thm:FFSingularValues`
(`eq:FF_sv_TE`, `eq:FF_sv_TM`). -/
theorem ffSingularValueBounds (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k Z : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (normM normN σTE σTM : ℝ)
    (hM : normM ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hN : normN ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2))
    (hTE : σTE = k * √Z * normM) (hTM : σTM = k * √Z * normN) :
    -- (i)
    (normM ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3)
        / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2) ∧
      normN ^ 2 ≤ 5 / (2 * k ^ 2) *
        (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * ((((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2))) ∧
    -- (ii)
    ((k * a) ^ 2 ≤ 2 * ℓ + 3 →
      1 / 4 * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3)
        / ((2 * ℓ + 3) * ((((2 * ℓ + 1)‼ : ℕ) : ℝ)) ^ 2)) ≤ normM ^ 2) ∧
    -- (iii)
    (σTE ≤ k * √Z * a ^ ((3 : ℝ) / 2) * (k * a) ^ ℓ
        / ((((2 * ℓ + 1)‼ : ℕ) : ℝ) * √(2 * ℓ + 3)) ∧
      σTM ≤ √(5 * Z * a / (2 * (2 * ℓ + 1))) * (k * a) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) :=
  ⟨⟨ffNormM_sq_le j J hjJ hJ ha hk ℓ normM hM,
    ffNormN_sq_le j J hjJ hJ hrec ha hk ℓ hℓ normN hN⟩,
   fun hka => ffNormM_sq_lower j J hjJ hJ hser hrec ha hk ℓ hℓ normM hM hka,
   ⟨(le_abs_self _).trans (ffSVTE_abs_le j J hjJ hJ ha hk hZ ℓ normM σTE hM hTE),
    (le_abs_self _).trans (ffSVTM_abs_le j J hjJ hJ hrec ha hk hZ ℓ hℓ normN σTM hN hTM)⟩⟩

/-- The geometric bounds `eq:FFSVGeometricTE` and `eq:FFSVGeometricTM` for the absolute values,
with the constant `C_q = max {k √Z a^(3/2) / √5, √(5Za/6)} e^(ka/q)` of the thesis proof. -/
theorem ffSV_abs_le_geom (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k Z q : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (hq : 0 < q)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (normM normN σTE σTM : ℝ)
    (hM : normM ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hN : normN ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2))
    (hTE : σTE = k * √Z * normM) (hTM : σTM = k * √Z * normN) :
    |σTE| ≤ max (k * √Z * a ^ ((3 : ℝ) / 2) / √5) (√(5 * Z * a / 6)) * Real.exp (k * a / q)
        * q ^ ℓ ∧
      |σTM| ≤ max (k * √Z * a ^ ((3 : ℝ) / 2) / √5) (√(5 * Z * a / 6)) * Real.exp (k * a / q)
        * q ^ ℓ := by
  have hka : 0 ≤ k * a := by positivity
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hf : (0 : ℝ) < ℓ ! := by exact_mod_cast Nat.factorial_pos ℓ
  -- `eq:DoubleFactorialLower`: `ℓ! ≤ (2ℓ-1)!! ≤ (2ℓ+1)!!`.
  have hf1 : (ℓ ! : ℝ) ≤ (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast factorial_le_dfac ℓ
  have hf2 : (ℓ ! : ℝ) ≤ (((2 * ℓ + 1)‼ : ℕ) : ℝ) := hf1.trans (dfac_le_dfac ℓ hℓ)
  have hexp := pow_div_factorial_le_geom hka hq ℓ
  have hE : 0 < Real.exp (k * a / q) := Real.exp_pos _
  constructor
  · set A := k * √Z * a ^ ((3 : ℝ) / 2) with hA
    have hA0 : 0 ≤ A := by positivity
    calc |σTE| ≤ A * (k * a) ^ ℓ / ((((2 * ℓ + 1)‼ : ℕ) : ℝ) * √(2 * ℓ + 3)) :=
          ffSVTE_abs_le j J hjJ hJ ha hk hZ ℓ normM σTE hM hTE
      _ = A / √(2 * ℓ + 3) * ((k * a) ^ ℓ / (((2 * ℓ + 1)‼ : ℕ) : ℝ)) := by ring
      _ ≤ A / √5 * ((k * a) ^ ℓ / (ℓ ! : ℝ)) := by
          gcongr
          linarith
      _ ≤ A / √5 * (q ^ ℓ * Real.exp (k * a / q)) := by gcongr
      _ = A / √5 * Real.exp (k * a / q) * q ^ ℓ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc |σTM| ≤ √(5 * Z * a / (2 * (2 * ℓ + 1))) * (k * a) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ) :=
          ffSVTM_abs_le j J hjJ hJ hrec ha hk hZ ℓ hℓ normN σTM hN hTM
      _ = √(5 * Z * a / (2 * (2 * ℓ + 1))) * ((k * a) ^ ℓ / (((2 * ℓ - 1)‼ : ℕ) : ℝ)) := by
          ring
      _ ≤ √(5 * Z * a / 6) * ((k * a) ^ ℓ / (ℓ ! : ℝ)) := by
          gcongr
          linarith
      _ ≤ √(5 * Z * a / 6) * (q ^ ℓ * Real.exp (k * a / q)) := by gcongr
      _ = √(5 * Z * a / 6) * Real.exp (k * a / q) * q ^ ℓ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Corollary (Geometric Decay of the Far-Field Singular Values)**,
`cor:FFSingularValuesGeometric`.  Here `normM ℓ = ‖M^reg_ℓ‖_J`, `normN ℓ = ‖N^reg_ℓ‖_J` are given
by `lem:MultipoleNorms` and `σTE ℓ = σ^TE_ℓ`, `σTM ℓ = σ^TM_ℓ` by `thm:FFSingularValues`, for
every `ℓ ≥ 1`.  The first part is `eq:FFSVGeometric`, the second part `eq:FFSVGeometricO`. -/
theorem ffSingularValuesGeometric (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(π / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {a k Z q : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (hq : 0 < q) (_hq1 : q < 1)
    (normM normN σTE σTM : ℕ → ℝ)
    (hM : ∀ ℓ : ℕ, 1 ≤ ℓ → normM ℓ ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hN : ∀ ℓ : ℕ, 1 ≤ ℓ → normN ℓ ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2))
    (hTE : ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ = k * √Z * normM ℓ)
    (hTM : ∀ ℓ : ℕ, 1 ≤ ℓ → σTM ℓ = k * √Z * normN ℓ) :
    (∃ C : ℝ, 0 < C ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ ≤ C * q ^ ℓ ∧ σTM ℓ ≤ C * q ^ ℓ) ∧
    (σTE =O[atTop] fun ℓ => q ^ ℓ) ∧ (σTM =O[atTop] fun ℓ => q ^ ℓ) := by
  set C := max (k * √Z * a ^ ((3 : ℝ) / 2) / √5) (√(5 * Z * a / 6)) * Real.exp (k * a / q)
    with hC
  have hC0 : 0 < C := by
    have : 0 < k * √Z * a ^ ((3 : ℝ) / 2) / √5 := by
      have := Real.sqrt_pos.mpr hZ; positivity
    exact mul_pos (lt_max_of_lt_left this) (Real.exp_pos _)
  have hb := fun ℓ (hℓ : 1 ≤ ℓ) => ffSV_abs_le_geom j J hjJ hJ hrec ha hk hZ hq ℓ hℓ
    (normM ℓ) (normN ℓ) (σTE ℓ) (σTM ℓ) (hM ℓ hℓ) (hN ℓ hℓ) (hTE ℓ hℓ) (hTM ℓ hℓ)
  have hnorm : ∀ ℓ : ℕ, ‖q ^ ℓ‖ = q ^ ℓ := fun ℓ =>
    Real.norm_of_nonneg (pow_nonneg hq.le ℓ)
  refine ⟨⟨C, hC0, fun ℓ hℓ => ⟨(le_abs_self _).trans (hb ℓ hℓ).1,
    (le_abs_self _).trans (hb ℓ hℓ).2⟩⟩, ?_, ?_⟩
  · refine IsBigO.of_bound C (eventually_atTop.2 ⟨1, fun ℓ hℓ => ?_⟩)
    rw [Real.norm_eq_abs, hnorm]
    exact (hb ℓ hℓ).1
  · refine IsBigO.of_bound C (eventually_atTop.2 ⟨1, fun ℓ hℓ => ?_⟩)
    rw [Real.norm_eq_abs, hnorm]
    exact (hb ℓ hℓ).2

end Thesis
