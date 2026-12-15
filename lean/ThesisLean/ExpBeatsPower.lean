/-
Lemma (Exponential Decay in the Square Root Beats Powers), appendix,
label `lem:ExpBeatsPower`.

Let `q ∈ ℝ` with `0 < q < 1`, let `c ∈ ℝ_{>0}` and let `γ ∈ ℝ`.  Then
  `M^γ q^(c √M) → 0`  as `M → ∞`.

The proof is that of the thesis: with `b = c ln(1/q) > 0` and `t = √M`,
`M^γ q^(c √M) = t^(2γ) e^(-b t)`, and `t^(2γ) e^(-b t) → 0` as `t → ∞`
(Olver et al. (4.4.15), here Mathlib's `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`).
-/
import Mathlib

open Filter Topology Real

namespace Thesis

/-- **Lemma (Exponential Decay in the Square Root Beats Powers)**, `lem:ExpBeatsPower`. -/
theorem expBeatsPower {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (γ : ℝ) :
    Tendsto (fun M : ℝ => M ^ γ * q ^ (c * √M)) atTop (𝓝 0) := by
  -- `b = c ln(1/q) > 0`.
  set b := c * Real.log q⁻¹ with hb
  have hb0 : 0 < b := mul_pos hc (Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1))
  -- `t^(2γ) e^(-b t) → 0` as `t → ∞`, composed with `t = √M → ∞`.
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * γ) b hb0).comp
    Real.tendsto_sqrt_atTop
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  simp only [Function.comp_apply]
  -- `(√M)^(2γ) = M^γ` and `e^(-b √M) = q^(c √M)`.
  have h1 : (√M) ^ (2 * γ) = M ^ γ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM]
    congr 1
    ring
  have h2 : Real.exp (-b * √M) = q ^ (c * √M) := by
    rw [Real.rpow_def_of_pos hq0, hb, Real.log_inv]
    congr 1
    ring
  rw [h1, h2]

/-- The same limit along the natural numbers `M ∈ ℕ`, as used in the thesis. -/
theorem expBeatsPower_nat {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (γ : ℝ) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ γ * q ^ (c * √(M : ℝ))) atTop (𝓝 0) :=
  (expBeatsPower hq0 hq1 hc γ).comp tendsto_natCast_atTop_atTop

end Thesis
