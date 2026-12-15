/-
Lemma (Spherical Bessel and Hankel Functions of Large Order), proofs/14_NFSingularValues.tex,
label `lem:LargeOrder`.

Let `x ∈ ℝ_{>0}` be fixed.  Asymptotic equivalence `f_ℓ ≃ g_ℓ`
(Definition (Asymptotic Equivalence of Sequences), label `def:SequenceAsymptoticEquivalence`)
means `f_ℓ / g_ℓ → 1` as `ℓ → ∞`.
(i)  As `ℓ → ∞`,
       `j_ℓ(x) ≃ x^ℓ / (2ℓ+1)!!`,   `(x j_ℓ)'(x) ≃ (ℓ+1) x^ℓ / (2ℓ+1)!!`   (`eq:LargeOrderBessel`),
     and for every `ℓ ∈ ℕ`
       `|(2ℓ+1)!! / x^ℓ · j_ℓ(x) - 1| ≤ e^{x²/(2(2ℓ+3))} - 1`   (`eq:LargeOrderBesselError`),
     and for every `ℓ ∈ ℕ` with `ℓ ≥ 2`
       `|(2ℓ+1)!! / ((ℓ+1) x^ℓ) · (x j_ℓ)'(x) - 1| ≤ 3 (e^{x²/(2(2ℓ+1))} - 1)`
                                                            (`eq:LargeOrderBesselDerivError`).
(ii) As `ℓ → ∞`,
       `|h_ℓ^(1)(x)| ≃ (2ℓ-1)!! / x^{ℓ+1}`,   `|(x h_ℓ^(1))'(x)| ≃ ℓ (2ℓ-1)!! / x^{ℓ+1}`
                                                            (`eq:LargeOrderHankel`),
     and for every `ℓ ∈ ℕ`
       `|x^{2ℓ+2} / ((2ℓ-1)!!)² · |h_ℓ^(1)(x)|² - 1| ≤ e^{2x²/ℓ} - 1`
                                                            (`eq:LargeOrderHankelError`).

The spherical Bessel functions `j_ℓ`, `y_ℓ` are not part of Mathlib.  They are arbitrary
functions `j y : ℕ → ℝ → ℝ`, `h_ℓ^(1) = j_ℓ + i y_ℓ` (`def:bessel_hankel`), and exactly the
facts cited in the thesis proof are assumed:
* Olver et al. (10.53.1): `j_ℓ(x) = x^ℓ ∑ₙ (-x²/2)ⁿ / (n! (2ℓ+2n+1)!!)` for `x > 0`;
* Olver et al. (10.49.17), (10.49.18):
  `j_ℓ(x)² + y_ℓ(x)² = ∑_{m=0}^ℓ s_m(ℓ+1/2) / x^(2m+2)` for `x > 0`;
* the recurrence `eq:xf_derivative` (from Olver et al. (10.51.2)), for `j` and for `h^(1)`:
  `(x f_ℓ)'(x) = x f_{ℓ-1}(x) - ℓ f_ℓ(x)` for `ℓ ≥ 1`, `x > 0`.
`ℕ` starts at `0` in Lean.  The bound `eq:LargeOrderBesselError` is proved for every `ℓ ≥ 0`,
the bound `eq:LargeOrderBesselDerivError` for every `ℓ ≥ 1` (this contains `ℓ ≥ 2`), and
`eq:LargeOrderHankelError` for every `ℓ ≥ 1`.  The double factorial `(2ℓ-1)!!` is
`(2 * ℓ - 1)‼` in `ℕ`.  The derivative `(x j_ℓ)'(x)` is `deriv (fun t => t * j ℓ t) x`.
-/
import ThesisLean.Common

open Nat Finset Filter Topology Complex

namespace Thesis

/-- The exponential series without its term with index `0`:
`∑_{n ≥ 1} b^n / n! = e^b - 1`. -/
theorem largeOrder_hasSum_exp_sub_one (b : ℝ) :
    HasSum (fun n : ℕ => b ^ (n + 1) / ((n + 1)! : ℝ)) (Real.exp b - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp b
  rw [← Real.exp_eq_exp_ℝ] at h
  have := (hasSum_nat_add_iff' 1).mpr h
  simpa using this

/-- `(2ℓ+1)!! (2ℓ+3)^n ≤ (2ℓ+2n+1)!!`. -/
theorem largeOrder_doubleFactorial_pow_le (ℓ n : ℕ) :
    (2 * ℓ + 1)‼ * (2 * ℓ + 3) ^ n ≤ (2 * ℓ + 2 * n + 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * ℓ + 2 * (n + 1) + 1 = (2 * ℓ + 2 * n + 1) + 2 by ring,
      Nat.doubleFactorial_add_two, pow_succ]
    calc (2 * ℓ + 1)‼ * ((2 * ℓ + 3) ^ n * (2 * ℓ + 3))
        = (2 * ℓ + 3) * ((2 * ℓ + 1)‼ * (2 * ℓ + 3) ^ n) := by ring
      _ ≤ (2 * ℓ + 2 * n + 1 + 2) * (2 * ℓ + 2 * n + 1)‼ :=
        Nat.mul_le_mul (by omega) ih

/-- The bound `(2ℓ+1)!! |T_n| ≤ (x²/(2(2ℓ+3)))^n / n!` for the terms `T_n` of (10.53.1). -/
theorem largeOrder_norm_besselTerm_le (ℓ : ℕ) (x : ℝ) (n : ℕ) :
    ‖((2 * ℓ + 1)‼ : ℝ) * besselTerm ℓ x n‖ ≤
      (x ^ 2 / (2 * (2 * ℓ + 3))) ^ n / (n ! : ℝ) := by
  have hD : (0 : ℝ) < ((2 * ℓ + 2 * n + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hD0 : (0 : ℝ) < ((2 * ℓ + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hc : (0 : ℝ) < 2 * ℓ + 3 := by positivity
  have hf : (0 : ℝ) < (n ! : ℝ) := by positivity
  have key : ((2 * ℓ + 1)‼ : ℝ) * (2 * ℓ + 3) ^ n ≤ ((2 * ℓ + 2 * n + 1)‼ : ℝ) := by
    exact_mod_cast largeOrder_doubleFactorial_pow_le ℓ n
  have ha : (0 : ℝ) ≤ x ^ 2 / 2 := by positivity
  calc ‖((2 * ℓ + 1)‼ : ℝ) * besselTerm ℓ x n‖
      = (x ^ 2 / 2) ^ n / (n ! : ℝ) * (((2 * ℓ + 1)‼ : ℝ) / ((2 * ℓ + 2 * n + 1)‼ : ℝ)) := by
        rw [besselTerm, norm_mul, norm_div, norm_mul, norm_pow, norm_neg,
          Real.norm_of_nonneg ha, Real.norm_of_nonneg hD0.le, Real.norm_of_nonneg hD.le,
          Real.norm_of_nonneg hf.le]
        ring
    _ ≤ (x ^ 2 / 2) ^ n / (n ! : ℝ) * (1 / (2 * ℓ + 3) ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ hD (by positivity)]
        linarith
    _ = (x ^ 2 / (2 * (2 * ℓ + 3))) ^ n / (n ! : ℝ) := by
        rw [← div_div, div_pow (x ^ 2 / 2)]
        ring

/-- Part (i), first error bound `eq:LargeOrderBesselError`:
`|(2ℓ+1)!! / x^ℓ · j_ℓ(x) - 1| ≤ e^{x²/(2(2ℓ+3))} - 1`. -/
theorem largeOrderBesselError (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    |((2 * ℓ + 1)‼ : ℝ) / x ^ ℓ * j ℓ x - 1| ≤ Real.exp (x ^ 2 / (2 * (2 * ℓ + 3))) - 1 := by
  set t : ℕ → ℝ := fun n => ((2 * ℓ + 1)‼ : ℝ) * besselTerm ℓ x n with ht
  set b : ℝ := x ^ 2 / (2 * (2 * ℓ + 3))
  have hsum : Summable t :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial b)
      (largeOrder_norm_besselTerm_le ℓ x)
  have hx' : x ^ ℓ ≠ 0 := pow_ne_zero _ hx.ne'
  have heq : ((2 * ℓ + 1)‼ : ℝ) / x ^ ℓ * j ℓ x = ∑' n, t n := by
    rw [hser ℓ x hx, ht, tsum_mul_left]
    field_simp
  have ht0 : t 0 = 1 := by
    have : (0 : ℝ) < ((2 * ℓ + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
    simp only [ht, besselTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      mul_zero, add_zero]
    field_simp
  rw [heq, hsum.tsum_eq_zero_add, ht0, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (largeOrder_hasSum_exp_sub_one b)
    (fun n => largeOrder_norm_besselTerm_le ℓ x (n + 1))

/-- Part (i), second error bound `eq:LargeOrderBesselDerivError`:
`|(2ℓ+1)!! / ((ℓ+1) x^ℓ) · (x j_ℓ)'(x) - 1| ≤ 3 (e^{x²/(2(2ℓ+1))} - 1)`.
The thesis states it for `ℓ ≥ 2`; the proof works for every `ℓ ≥ 1`. -/
theorem largeOrderBesselDerivError (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    |((2 * ℓ + 1)‼ : ℝ) / ((ℓ + 1) * x ^ ℓ) * deriv (fun t => t * j ℓ t) x - 1| ≤
      3 * (Real.exp (x ^ 2 / (2 * (2 * ℓ + 1))) - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [(hrec _ hℓ x hx).deriv, show n + 1 - 1 = n by omega]
  -- The relative errors `δ_n` and `δ_{n+1}` (`eq:LargeOrderBesselRelativeError`).
  have h1 := largeOrderBesselError j hser n hx
  have h2 := largeOrderBesselError j hser (n + 1) hx
  have hA : (0 : ℝ) < ((2 * n + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  -- `(2ℓ+1)!! = (2ℓ+1) (2ℓ-1)!!` (`eq:LargeOrderBesselRecurrence`).
  have hA3 : (((2 * (n + 1) + 1)‼ : ℕ) : ℝ) = (2 * n + 3) * ((2 * n + 1)‼ : ℕ) := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, Nat.doubleFactorial_add_two]
    push_cast; ring
  rw [hA3] at h2 ⊢
  set A : ℝ := (((2 * n + 1)‼ : ℕ) : ℝ)
  set E := Real.exp (x ^ 2 / (2 * (2 * (n : ℝ) + 3))) - 1 with hEdef
  have hE : 0 ≤ E := by
    rw [hEdef, sub_nonneg]; exact Real.one_le_exp (by positivity)
  have h2' : Real.exp (x ^ 2 / (2 * (2 * ((n + 1 : ℕ) : ℝ) + 3))) - 1 ≤ E := by
    rw [hEdef, sub_le_sub_iff_right, Real.exp_le_exp]
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  rw [show (2 : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * (2 * n + 3) by push_cast; ring]
  set d1 := A / x ^ n * j n x - 1 with hd1
  set d2 := (2 * n + 3) * A / x ^ (n + 1) * j (n + 1) x - 1 with hd2
  -- The relative error `η_ℓ` (`eq:LargeOrderBesselDerivativeQuotient`).
  have key : (2 * n + 3) * A / ((((n + 1 : ℕ) : ℝ) + 1) * x ^ (n + 1)) *
      (x * j n x - ((n + 1 : ℕ) : ℝ) * j (n + 1) x) - 1 =
      ((2 * n + 3) * d1 - (n + 1) * d2) / (n + 2) := by
    rw [hd1, hd2]
    push_cast
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 2),
    div_le_iff₀ (by positivity)]
  have hd1' : |d1| ≤ E := h1
  have hd2' : |d2| ≤ E := h2.trans h2'
  calc |(2 * (n : ℝ) + 3) * d1 - (n + 1) * d2|
      ≤ (2 * n + 3) * |d1| + (n + 1) * |d2| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 3),
          abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    _ ≤ (2 * n + 3) * E + (n + 1) * E := by gcongr
    _ ≤ 3 * E * (n + 2) := by nlinarith

/-- `e^{c/g_ℓ} - 1 → 0` if `g_ℓ → ∞`. -/
theorem largeOrder_tendsto_exp_div_sub_one {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) (c : ℝ) :
    Tendsto (fun ℓ => Real.exp (c / g ℓ) - 1) atTop (𝓝 0) := by
  have h1 : Tendsto (fun ℓ => c / g ℓ) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds hg
  have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
  simpa using h2

/-- A sequence `q_ℓ` with `|q_ℓ - 1| ≤ b_ℓ` for large `ℓ` and `b_ℓ → 0` tends to `1`. -/
theorem largeOrder_tendsto_one_of_abs_sub_le {q b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ ℓ in atTop, |q ℓ - 1| ≤ b ℓ) : Tendsto q atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa [Real.norm_eq_abs] using h) hb

/-- `a ℓ + b → ∞` for `a > 0`. -/
theorem largeOrder_tendsto_affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun ℓ : ℕ => a * (ℓ : ℝ) + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b
    (Filter.Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop)

/-- Part (i), first relation of `eq:LargeOrderBessel`: `j_ℓ(x) ≃ x^ℓ / (2ℓ+1)!!`. -/
theorem largeOrderBessel (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ℓ : ℕ => j ℓ x / (x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ))) atTop (𝓝 1) := by
  have hb := largeOrder_tendsto_exp_div_sub_one
    ((largeOrder_tendsto_affine (by norm_num : (0 : ℝ) < 4) 6).congr
      (fun ℓ => by ring : ∀ ℓ : ℕ, 4 * (ℓ : ℝ) + 6 = 2 * (2 * ℓ + 3))) (x ^ 2)
  refine largeOrder_tendsto_one_of_abs_sub_le hb (Eventually.of_forall fun ℓ => ?_)
  rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
  exact largeOrderBesselError j hser ℓ hx

/-- Part (i), second relation of `eq:LargeOrderBessel`:
`(x j_ℓ)'(x) ≃ (ℓ+1) x^ℓ / (2ℓ+1)!!`. -/
theorem largeOrderBesselDeriv (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ℓ : ℕ => deriv (fun t => t * j ℓ t) x / ((ℓ + 1) * x ^ ℓ / ((2 * ℓ + 1)‼ : ℝ)))
      atTop (𝓝 1) := by
  have hb := (largeOrder_tendsto_exp_div_sub_one
    ((largeOrder_tendsto_affine (by norm_num : (0 : ℝ) < 4) 2).congr
      (fun ℓ => by ring : ∀ ℓ : ℕ, 4 * (ℓ : ℝ) + 2 = 2 * (2 * ℓ + 1))) (x ^ 2)).const_mul 3
  rw [mul_zero] at hb
  refine largeOrder_tendsto_one_of_abs_sub_le hb ((eventually_ge_atTop 1).mono fun ℓ hℓ => ?_)
  rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
  exact largeOrderBesselDerivError j hser hrec ℓ hℓ hx

/-! ### Part (ii): the spherical Hankel function -/

/-- The spherical Hankel function of the first kind, `h_ℓ^(1)(x) = j_ℓ(x) + i y_ℓ(x)`. -/
noncomputable def largeOrderHankel1 (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (x : ℝ) : ℂ :=
  (j ℓ x : ℂ) + I * (y ℓ x : ℂ)

/-- `|h_ℓ^(1)(x)|² = j_ℓ(x)² + y_ℓ(x)²` (`eq:LargeOrderHankelModulus`). -/
theorem largeOrder_norm_hankel1_sq (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (x : ℝ) :
    ‖largeOrderHankel1 j y ℓ x‖ ^ 2 = j ℓ x ^ 2 + y ℓ x ^ 2 := by
  rw [Complex.sq_norm, largeOrderHankel1, mul_comm, Complex.normSq_add_mul_I]

/-- `(2ℓ)! = 2^ℓ ℓ! (2ℓ-1)!!`. -/
theorem largeOrder_factorial_two_mul (ℓ : ℕ) : (2 * ℓ)! = 2 ^ ℓ * ℓ ! * (2 * ℓ - 1)‼ := by
  rcases ℓ with _ | k
  · simp
  · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- The last coefficient: `s_ℓ(ℓ+1/2) = ((2ℓ-1)!!)²` (`eq:LargeOrderHankelLastTerm`). -/
theorem largeOrder_sCoeff_self (ℓ : ℕ) : sCoeff ℓ ℓ = (((2 * ℓ - 1)‼ : ℕ) : ℝ) ^ 2 := by
  have h' : ((2 * ℓ)! : ℝ) = 2 ^ ℓ * (ℓ ! : ℝ) * ((2 * ℓ - 1)‼ : ℝ) := by
    exact_mod_cast largeOrder_factorial_two_mul ℓ
  have hf : (ℓ ! : ℝ) ≠ 0 := by positivity
  rw [sCoeff, show ℓ + ℓ = 2 * ℓ by ring, Nat.sub_self, Nat.factorial_zero, h']
  field_simp
  ring

/-- The pair bound `eq:LargeOrderHankelPairBound`, multiplied over the pairs:
`2^k (ℓ(ℓ-1)⋯(ℓ-k+1))² ≤ (2ℓ)(2ℓ-1)⋯(2ℓ-2k+1)` for `k ≤ ℓ`. -/
theorem largeOrder_two_pow_descFactorial_sq_le (ℓ : ℕ) :
    ∀ k, k ≤ ℓ → 2 ^ k * (ℓ.descFactorial k) ^ 2 ≤ (2 * ℓ).descFactorial (2 * k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨e, rfl⟩ : ∃ e, ℓ = k + 1 + e := ⟨ℓ - (k + 1), by omega⟩
    have ih' := ih (by omega)
    rw [Nat.descFactorial_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.descFactorial_succ,
      Nat.descFactorial_succ, show k + 1 + e - k = e + 1 by omega,
      show 2 * (k + 1 + e) - (2 * k + 1) = 2 * e + 1 by omega,
      show 2 * (k + 1 + e) - 2 * k = 2 * e + 2 by omega]
    calc 2 ^ (k + 1) * ((e + 1) * (k + 1 + e).descFactorial k) ^ 2
        = (2 * (e + 1) ^ 2) * (2 ^ k * (k + 1 + e).descFactorial k ^ 2) := by ring
      _ ≤ ((2 * e + 1) * (2 * e + 2)) * (2 * (k + 1 + e)).descFactorial (2 * k) :=
        Nat.mul_le_mul (by nlinarith) ih'
      _ = (2 * e + 1) * ((2 * e + 2) * (2 * (k + 1 + e)).descFactorial (2 * k)) := by ring

/-- The `j` factors `2ℓ, …, 2ℓ-j+1` are at least `ℓ`: `ℓ^k ≤ (2ℓ)(2ℓ-1)⋯(2ℓ-k+1)`. -/
theorem largeOrder_pow_le_descFactorial (ℓ k : ℕ) (h : k ≤ ℓ) :
    ℓ ^ k ≤ (2 * ℓ).descFactorial k :=
  (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_sub_le_descFactorial (2 * ℓ) k)

/-- The term quotient bound of `eq:LargeOrderHankelErrorChain`, cleared of denominators, with
`ℓ = m + k`: `(2m)! (ℓ+m)! ℓ^k ≤ 2^k 2^{2m} (m!)² ((2ℓ-1)!!)²`. -/
theorem largeOrder_nat_ineq (m k : ℕ) :
    (2 * m)! * (m + k + m)! * (m + k) ^ k ≤
      2 ^ k * (2 ^ (2 * m) * (m !) ^ 2 * ((2 * (m + k) - 1)‼) ^ 2) := by
  set ℓ := m + k with hℓ
  have hA : ℓ ! = m ! * ℓ.descFactorial k := by
    have := Nat.factorial_mul_descFactorial (show k ≤ ℓ by omega)
    rw [show ℓ - k = m by omega] at this
    exact this.symm
  have hB : (2 * ℓ)! = (2 * m)! * (2 * ℓ).descFactorial (2 * k) := by
    have := Nat.factorial_mul_descFactorial (show 2 * k ≤ 2 * ℓ by omega)
    rw [show 2 * ℓ - 2 * k = 2 * m by omega] at this
    exact this.symm
  have hC : (2 * ℓ)! = (m + k + m)! * (2 * ℓ).descFactorial k := by
    have := Nat.factorial_mul_descFactorial (show k ≤ 2 * ℓ by omega)
    rw [show 2 * ℓ - k = m + k + m by omega] at this
    exact this.symm
  have hD := largeOrder_factorial_two_mul ℓ
  have hE := largeOrder_two_pow_descFactorial_sq_le ℓ k (by omega)
  have hF := largeOrder_pow_le_descFactorial ℓ k (by omega)
  have hP : 0 < 2 ^ k * (ℓ !) ^ 2 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hP
  calc (2 * m)! * (m + k + m)! * ℓ ^ k * (2 ^ k * (ℓ !) ^ 2)
      = ((2 * m)! * (m + k + m)! * (m !) ^ 2) * (ℓ ^ k * (2 ^ k * (ℓ.descFactorial k) ^ 2)) := by
        rw [hA]; ring
    _ ≤ ((2 * m)! * (m + k + m)! * (m !) ^ 2) *
          ((2 * ℓ).descFactorial k * (2 * ℓ).descFactorial (2 * k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hF hE)
    _ = (m !) ^ 2 * (((2 * m)! * (2 * ℓ).descFactorial (2 * k)) *
          ((m + k + m)! * (2 * ℓ).descFactorial k)) := by ring
    _ = (m !) ^ 2 * ((2 * ℓ)! * (2 * ℓ)!) := by rw [← hB, ← hC]
    _ = (m !) ^ 2 * ((2 ^ ℓ * ℓ ! * (2 * ℓ - 1)‼) * (2 ^ ℓ * ℓ ! * (2 * ℓ - 1)‼)) := by rw [hD]
    _ = 2 ^ k * (2 ^ (2 * m) * (m !) ^ 2 * ((2 * ℓ - 1)‼) ^ 2) * (2 ^ k * (ℓ !) ^ 2) := by
        rw [hℓ]; ring

/-- The quotient `ρ_k(x)` of the terms with `m = ℓ-k` and `m = ℓ` in the sum formula is at most
`(2x²/ℓ)^k / k!` (`eq:LargeOrderHankelTermQuotient`, `eq:LargeOrderHankelErrorChain`). -/
theorem largeOrder_rho_le (ℓ k : ℕ) (hk : k ≤ ℓ) (hℓ : 1 ≤ ℓ) (x : ℝ) :
    sCoeff ℓ (ℓ - k) * x ^ (2 * k) / (((2 * ℓ - 1)‼ : ℕ) : ℝ) ^ 2 ≤
      (2 * x ^ 2 / ℓ) ^ k / (k ! : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + k := ⟨ℓ - k, by omega⟩
  rw [show m + k - k = m by omega, sCoeff, show m + k - m = k by omega]
  have hL : (0 : ℝ) < ((2 * (m + k) - 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hℓ' : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
  have hN : ((2 * m)! * (m + k + m)! : ℝ) * ((m + k : ℕ) : ℝ) ^ k ≤
      2 ^ k * (2 ^ (2 * m) * (m ! : ℝ) ^ 2 * (((2 * (m + k) - 1)‼ : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast largeOrder_nat_ineq m k
  calc ((2 * m)! * (m + k + m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ) ^ 2 * (k ! : ℝ)) * x ^ (2 * k)
        / (((2 * (m + k) - 1)‼ : ℕ) : ℝ) ^ 2
      = x ^ (2 * k) / (k ! : ℝ) * (((2 * m)! * (m + k + m)! : ℝ) /
          (2 ^ (2 * m) * (m ! : ℝ) ^ 2 * (((2 * (m + k) - 1)‼ : ℕ) : ℝ) ^ 2)) := by
        field_simp
    _ ≤ x ^ (2 * k) / (k ! : ℝ) * (2 ^ k / ((m + k : ℕ) : ℝ) ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by rw [pow_mul]; positivity)
          (by positivity))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ = (2 * x ^ 2 / ((m + k : ℕ) : ℝ)) ^ k / (k ! : ℝ) := by
        rw [div_pow, mul_pow, ← pow_mul]
        field_simp

/-- The sum formula, multiplied by `x^{2ℓ+2}` and reindexed by `k = ℓ - m`
(`eq:LargeOrderHankelQuotientSum`). -/
theorem largeOrder_sum_reflect (ℓ : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (2 * ℓ + 2) * ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2) =
      ∑ k ∈ Finset.range (ℓ + 1), sCoeff ℓ (ℓ - k) * x ^ (2 * k) := by
  rw [mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show ℓ + 1 - 1 - k = ℓ - k by omega,
    show x ^ (2 * ℓ + 2) = x ^ (2 * k) * x ^ (2 * (ℓ - k) + 2) by
      rw [← pow_add]; congr 1; omega]
  have : x ^ (2 * (ℓ - k) + 2) ≠ 0 := pow_ne_zero _ hx.ne'
  field_simp

/-- Part (ii), error bound `eq:LargeOrderHankelError`:
`|x^{2ℓ+2} / ((2ℓ-1)!!)² · |h_ℓ^(1)(x)|² - 1| ≤ e^{2x²/ℓ} - 1` for `ℓ ≥ 1`. -/
theorem largeOrderHankelError (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {x : ℝ} (hx : 0 < x) :
    |x ^ (2 * ℓ + 2) / ((2 * ℓ - 1)‼ : ℝ) ^ 2 * ‖largeOrderHankel1 j y ℓ x‖ ^ 2 - 1| ≤
      Real.exp (2 * x ^ 2 / ℓ) - 1 := by
  have hL : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  set L : ℝ := (((2 * ℓ - 1)‼ : ℕ) : ℝ) with hLdef
  set T : ℕ → ℝ := fun k => sCoeff ℓ (ℓ - k) * x ^ (2 * k) / L ^ 2 with hT
  have hq : x ^ (2 * ℓ + 2) / L ^ 2 * ‖largeOrderHankel1 j y ℓ x‖ ^ 2 =
      ∑ k ∈ Finset.range (ℓ + 1), T k := by
    rw [largeOrder_norm_hankel1_sq, hsum ℓ x hx, div_mul_eq_mul_div, largeOrder_sum_reflect ℓ hx,
      sum_div]
  rw [hq]
  have hT0 : T 0 = 1 := by
    simp only [hT, Nat.sub_zero, mul_zero, pow_zero, mul_one, largeOrder_sCoeff_self]
    exact div_self (by positivity)
  have hTnn : ∀ k, 0 ≤ T k := fun k => by
    simp only [hT, sCoeff]; positivity
  set b : ℝ := 2 * x ^ 2 / ℓ
  have hb : 0 ≤ b := by positivity
  have hge : 1 ≤ ∑ k ∈ Finset.range (ℓ + 1), T k := by
    rw [← hT0]
    exact single_le_sum (fun k _ => hTnn k) (mem_range.mpr (by omega))
  have hle : ∑ k ∈ Finset.range (ℓ + 1), T k ≤ Real.exp b :=
    (sum_le_sum fun k hk => largeOrder_rho_le ℓ k (by rw [mem_range] at hk; omega) hℓ x).trans
      (Real.sum_le_exp_of_nonneg hb _)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Part (ii), first relation of `eq:LargeOrderHankel`: `|h_ℓ^(1)(x)| ≃ (2ℓ-1)!! / x^{ℓ+1}`. -/
theorem largeOrderHankel (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ℓ : ℕ => ‖largeOrderHankel1 j y ℓ x‖ / (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)))
      atTop (𝓝 1) := by
  -- The squared quotient tends to `1` by the error bound.
  have hb := largeOrder_tendsto_exp_div_sub_one tendsto_natCast_atTop_atTop (2 * x ^ 2)
  have hq := largeOrder_tendsto_one_of_abs_sub_le hb
    ((eventually_ge_atTop 1).mono fun ℓ hℓ => largeOrderHankelError j y hsum ℓ hℓ hx)
  have hs := (Real.continuous_sqrt.tendsto 1).comp hq
  rw [Real.sqrt_one] at hs
  refine hs.congr fun ℓ => ?_
  -- The modulus is the square root of the squared modulus.
  have hL : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hsq : x ^ (2 * ℓ + 2) / ((2 * ℓ - 1)‼ : ℝ) ^ 2 * ‖largeOrderHankel1 j y ℓ x‖ ^ 2 =
      (‖largeOrderHankel1 j y ℓ x‖ / (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1))) ^ 2 := by
    rw [show 2 * ℓ + 2 = (ℓ + 1) * 2 by ring, pow_mul]
    field_simp
  simp only [Function.comp_apply]
  rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg _) (by positivity))]

/-- Part (ii), second relation of `eq:LargeOrderHankel`:
`|(x h_ℓ^(1))'(x)| ≃ ℓ (2ℓ-1)!! / x^{ℓ+1}`. -/
theorem largeOrderHankelDeriv (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * largeOrderHankel1 j y ℓ t)
        ((x : ℂ) * largeOrderHankel1 j y (ℓ - 1) x - (ℓ : ℂ) * largeOrderHankel1 j y ℓ x) x)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ℓ : ℕ => ‖deriv (fun t : ℝ => (t : ℂ) * largeOrderHankel1 j y ℓ t) x‖ /
      (ℓ * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1))) atTop (𝓝 1) := by
  set H := largeOrderHankel1 j y
  set r : ℕ → ℝ := fun ℓ => ‖H ℓ x‖ / (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)) with hr
  have hr1 : Tendsto r atTop (𝓝 1) := largeOrderHankel j y hsum hx
  -- The quotient `q_ℓ(x)` of `eq:LargeOrderHankelRatio`, shifted to `ℓ = n + 1`.
  have hg : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 * n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => r n * (x ^ 2 / (((n : ℝ) + 1) * (2 * n + 1)))) atTop (𝓝 0) := by
    simpa using hr1.mul (Filter.Tendsto.div_atTop tendsto_const_nhds hg)
  rw [← tendsto_add_atTop_iff_nat 1]
  have hr2 : Tendsto (fun n => r (n + 1)) atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).mpr hr1
  -- The quotient of the derivative differs from `r_{n+1}` by at most `q_{n+1}`
  -- (`eq:LargeOrderHankelSandwich`).
  have hbound : ∀ n : ℕ,
      |‖deriv (fun t : ℝ => (t : ℂ) * H (n + 1) t) x‖ /
        (((n + 1 : ℕ) : ℝ) * ((2 * (n + 1) - 1)‼ : ℝ) / x ^ (n + 1 + 1)) - r (n + 1)| ≤
        r n * (x ^ 2 / (((n : ℝ) + 1) * (2 * n + 1))) := by
    intro n
    rw [(hrec (n + 1) (by omega) x hx).deriv, show n + 1 - 1 = n by omega]
    have hLn : (0 : ℝ) < (((2 * n - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
    -- `(2ℓ-1)!! = (2ℓ-1)(2ℓ-3)!!` (`eq:LargeOrderHankelRecurrence`).
    have hL : (((2 * (n + 1) - 1)‼ : ℕ) : ℝ) = (2 * n + 1) * (((2 * n - 1)‼ : ℕ) : ℝ) := by
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
      push_cast; ring
    have htri : |‖(x : ℂ) * H n x - ((n + 1 : ℕ) : ℂ) * H (n + 1) x‖ -
        ((n : ℝ) + 1) * ‖H (n + 1) x‖| ≤ x * ‖H n x‖ := by
      have := abs_norm_sub_norm_le ((x : ℂ) * H n x - ((n + 1 : ℕ) : ℂ) * H (n + 1) x)
        (-(((n + 1 : ℕ) : ℂ) * H (n + 1) x))
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_natCast, Real.norm_of_nonneg hx.le] at this
      push_cast at this ⊢
      exact this
    simp only [hr]
    rw [hL]
    set A := ‖(x : ℂ) * H n x - ((n + 1 : ℕ) : ℂ) * H (n + 1) x‖
    set g : ℝ := ((n + 1 : ℕ) : ℝ) * ((2 * n + 1) * (((2 * n - 1)‼ : ℕ) : ℝ)) / x ^ (n + 1 + 1)
    have hgpos : 0 < g := by positivity
    have e1 : A / g - ‖H (n + 1) x‖ / ((2 * n + 1) * (((2 * n - 1)‼ : ℕ) : ℝ) / x ^ (n + 1 + 1)) =
        (A - ((n : ℝ) + 1) * ‖H (n + 1) x‖) / g := by
      simp only [g]; push_cast; field_simp
    have e2 : ‖H n x‖ / ((((2 * n - 1)‼ : ℕ) : ℝ) / x ^ (n + 1)) *
        (x ^ 2 / (((n : ℝ) + 1) * (2 * n + 1))) = x * ‖H n x‖ / g := by
      simp only [g]; push_cast; field_simp; ring
    rw [e1, e2, abs_div, abs_of_pos hgpos]
    exact div_le_div_of_nonneg_right htri hgpos.le
  have hdiff : Tendsto (fun n : ℕ => ‖deriv (fun t : ℝ => (t : ℂ) * H (n + 1) t) x‖ /
        (((n + 1 : ℕ) : ℝ) * ((2 * (n + 1) - 1)‼ : ℝ) / x ^ (n + 1 + 1)) - r (n + 1))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hq
  simpa using hdiff.add hr2

end Thesis
