/-
Propositions of proofs/16_SingularValueBoundsNF.tex on the TE singular values of the
near-field operator.

Proposition (Upper Bound for the TE Singular Values), label `prop:NFSVBoundTE`.
Let `ℓ ∈ ℕ` and let `R ∈ ℝ` with `R ≥ a`.  Then
  `σ^TE_ℓ(R) ≤ k Z a^(3/2) e^(2(kR)²) / ((2ℓ+1) √(2ℓ+3)) · (a/R)^ℓ`.

Proposition (Lower Bound for the TE Singular Values), label `prop:NFSVLowerTE`.
Let `R ∈ ℝ` with `R ≥ a` and let `ℓ ∈ ℕ` satisfy `(ka)² ≤ 2ℓ+3`.  Then
  `σ^TE_ℓ(R) ≥ k Z a^(3/2) / (2 (2ℓ+1) √(2ℓ+3)) · (a/R)^ℓ`.

Here `a, k, Z ∈ ℝ_{>0}` are the radius, the wavenumber and the wave impedance, and
`ℕ = {1, 2, …}`.  The spherical Hankel function `h_ℓ^(1) = j_ℓ + i y_ℓ` is `hankel1 j y` of
`ThesisLean/HankelBounds.lean`, where `j y : ℕ → ℝ → ℝ` are arbitrary real functions.
The singular values `σ^TE_ℓ(R)` and the norms `‖M^reg_ℓ‖`, `‖M^out_ℓ(R)‖` are arbitrary
real numbers `σ ℓ R`, `Mreg ℓ`, `Mout ℓ R`, subject to the following assumptions, which are
the results of other parts of the thesis that the proofs cite (restated in
`rem:NFSVFormulas`):
* `eq:NF_sv_product` of Theorem (Singular Values of the Near-Field Operator),
  label `thm:NFSingularValues`: `σ^TE_ℓ(R) = k² Z ‖M^reg_ℓ‖ ‖M^out_ℓ(R)‖` for `R ≥ a`;
* `eq:norm_M_out` of Lemma (Norms of the Multipoles), label `lem:MultipoleNorms`:
  `‖M^out_ℓ(R)‖² = R² |h_ℓ^(1)(kR)|²` with `‖M^out_ℓ(R)‖ ≥ 0` (for `R = a` this is the
  convention of the thesis that `‖M^out_ℓ‖` is the square root of this right-hand side);
* `‖M^reg_ℓ‖ ≥ 0` (it is a norm) and `eq:MregNormBound` of Proposition (Bounds for the
  Far-Field Singular Values), label `prop:FFSingularValueBounds`, part (i):
  `‖M^reg_ℓ‖² ≤ k^(2ℓ) a^(2ℓ+3) / ((2ℓ+3) ((2ℓ+1)!!)²)`;
* for the lower bound only, `eq:MregNormLower` of `prop:FFSingularValueBounds`, part (ii):
  if `(ka)² ≤ 2ℓ+3`, then `‖M^reg_ℓ‖² ≥ 1/4 · k^(2ℓ) a^(2ℓ+3) / ((2ℓ+3) ((2ℓ+1)!!)²)`;
* the sum formula of Olver et al. (10.49.17), (10.49.18), which is the hypothesis of
  `Thesis.hankelBounds` (Lemma (Bounds for Spherical Hankel Functions), label
  `lem:HankelBounds`, part (i)); the bounds `eq:NFSVHankel` are taken from that theorem.
The square roots in `eq:NFSVMregUpper`, `eq:NFSVMregLower` and `eq:NFSVNormMout`, the double
factorial identity `eq:NFSVDoubleFactorial` and the chains `eq:NFSVBoundTEChain` and
`eq:NFSVLowerTEChain` are verified.  The double factorials `(2ℓ-1)!!` and `(2ℓ+1)!!` are
`(2 * ℓ - 1)‼` and `(2 * ℓ + 1)‼` in `ℕ`, and `a^(3/2)` is the real power `a ^ ((3 : ℝ) / 2)`.
-/
import ThesisLean.HankelBounds

open Nat Finset

namespace Thesis.NFSVBoundsTE

/-- `eq:NFSVDoubleFactorial`: `(2ℓ+1)!! = (2ℓ+1) (2ℓ-1)!!` for `ℓ ≥ 1`. -/
theorem doubleFactorial_succ (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((2 * ℓ + 1)‼ : ℝ) = (2 * ℓ + 1) * ((2 * ℓ - 1)‼ : ℝ) := by
  rw [show 2 * ℓ + 1 = (2 * ℓ - 1) + 2 by omega, Nat.doubleFactorial_add_two]
  push_cast [show 2 * ℓ - 1 + 2 = 2 * ℓ + 1 by omega]
  ring

/-- `a^(3/2) = a √a` for `a > 0`. -/
theorem rpow_three_halves (a : ℝ) (ha : 0 < a) : a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha,
    Real.rpow_one]

/-- The common factor `k^ℓ a^(ℓ+3/2) / (√(2ℓ+3) (2ℓ+1)!!)` of `eq:NFSVMregUpper` and
`eq:NFSVMregLower`, with `a^(ℓ+3/2) = a^ℓ a √a`. -/
noncomputable def regFactor (k a : ℝ) (ℓ : ℕ) : ℝ :=
  k ^ ℓ * (a ^ ℓ * a * Real.sqrt a) / (Real.sqrt (2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ))

theorem regFactor_nonneg (k a : ℝ) (hk : 0 < k) (ha : 0 < a) (ℓ : ℕ) :
    0 ≤ regFactor k a ℓ := by
  unfold regFactor
  positivity

/-- The square of the common factor is the right-hand side of `eq:MregNormBound`. -/
theorem regFactor_sq (k a : ℝ) (ha : 0 < a) (ℓ : ℕ) :
    regFactor k a ℓ ^ 2 =
      k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2) := by
  unfold regFactor
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le,
    Real.sq_sqrt (by positivity)]
  ring

/-- `eq:NFSVMregUpper`: the square root of `eq:MregNormBound`. -/
theorem mreg_le (k a M : ℝ) (hk : 0 < k) (ha : 0 < a) (ℓ : ℕ) (hM : 0 ≤ M)
    (h : M ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2)) :
    M ≤ regFactor k a ℓ := by
  rw [← regFactor_sq k a ha] at h
  exact (pow_le_pow_iff_left₀ hM (regFactor_nonneg k a hk ha ℓ) two_ne_zero).mp h

/-- `eq:NFSVMregLower`: the square root of `eq:MregNormLower`. -/
theorem mreg_ge (k a M : ℝ) (hk : 0 < k) (ha : 0 < a) (ℓ : ℕ) (hM : 0 ≤ M)
    (h : 1 / 4 * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2)) ≤
      M ^ 2) :
    1 / 2 * regFactor k a ℓ ≤ M := by
  rw [← regFactor_sq k a ha, show (1 : ℝ) / 4 * regFactor k a ℓ ^ 2 =
    (1 / 2 * regFactor k a ℓ) ^ 2 by ring] at h
  have h0 : 0 ≤ 1 / 2 * regFactor k a ℓ := by
    have := regFactor_nonneg k a hk ha ℓ
    positivity
  exact (pow_le_pow_iff_left₀ h0 hM two_ne_zero).mp h

/-- `eq:NFSVNormMout`: the square root of `eq:norm_M_out`. -/
theorem mout_eq (R h M : ℝ) (hR : 0 < R) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hsq : M ^ 2 = R ^ 2 * h ^ 2) : M = R * h := by
  rw [← mul_pow] at hsq
  exact (pow_left_inj₀ hM (by positivity) two_ne_zero).mp hsq

/-- The last step of `eq:NFSVBoundTEChain` and `eq:NFSVLowerTEChain`: the double factorial
`(2ℓ-1)!!` cancels and the powers of `k`, `a` and `R` are collected. -/
theorem chain_last (k Z a R E : ℝ) (hk : 0 < k) (ha : 0 < a) (hR : 0 < R) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    k ^ 2 * Z * regFactor k a ℓ * (R * (E * ((2 * ℓ - 1)‼ : ℝ) / (k * R) ^ (ℓ + 1))) =
      k * Z * a ^ ((3 : ℝ) / 2) * E / ((2 * ℓ + 1) * Real.sqrt (2 * ℓ + 3)) * (a / R) ^ ℓ := by
  have hD : (0 : ℝ) < ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hs : 0 < Real.sqrt (2 * ℓ + 3) := Real.sqrt_pos.mpr (by positivity)
  rw [regFactor, doubleFactorial_succ ℓ hℓ, rpow_three_halves a ha, div_pow]
  field_simp
  ring

end Thesis.NFSVBoundsTE

namespace Thesis

open NFSVBoundsTE

/-- **Proposition (Upper Bound for the TE Singular Values)**, `prop:NFSVBoundTE`
(`eq:NFSVBoundTE`): for `ℓ ∈ ℕ` and `R ≥ a`,
`σ^TE_ℓ(R) ≤ k Z a^(3/2) e^(2(kR)²) / ((2ℓ+1) √(2ℓ+3)) · (a/R)^ℓ`. -/
theorem nfSVBoundTE (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (k Z a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (σ : ℕ → ℝ → ℝ) (Mreg : ℕ → ℝ) (Mout : ℕ → ℝ → ℝ)
    (hσ : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → σ ℓ R = k ^ 2 * Z * Mreg ℓ * Mout ℓ R)
    (hMout_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → 0 ≤ Mout ℓ R)
    (hMout : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R →
      Mout ℓ R ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2)
    (hMreg_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → 0 ≤ Mreg ℓ)
    (hMreg_upper : ∀ (ℓ : ℕ), 1 ≤ ℓ →
      Mreg ℓ ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2))
    (hZ : 0 < Z) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (R : ℝ) (hR : a ≤ R) :
    σ ℓ R ≤ k * Z * a ^ ((3 : ℝ) / 2) * Real.exp (2 * (k * R) ^ 2) /
      ((2 * ℓ + 1) * Real.sqrt (2 * ℓ + 3)) * (a / R) ^ ℓ := by
  have hR0 : 0 < R := ha.trans_le hR
  have hx : 0 < k * R := mul_pos hk hR0
  -- `eq:NFSVMregUpper`, `eq:NFSVNormMout` and the upper bound of `eq:NFSVHankel`.
  have hreg := mreg_le k a (Mreg ℓ) hk ha ℓ (hMreg_nonneg ℓ hℓ) (hMreg_upper ℓ hℓ)
  have hout := mout_eq R _ (Mout ℓ R) hR0 (norm_nonneg _) (hMout_nonneg ℓ hℓ R hR)
    (hMout ℓ hℓ R hR)
  have hhank := (hankelBounds j y hsum ℓ (k * R) hx).2.2
  -- The chain `eq:NFSVBoundTEChain`.
  calc σ ℓ R = k ^ 2 * Z * Mreg ℓ * Mout ℓ R := hσ ℓ hℓ R hR
    _ ≤ k ^ 2 * Z * regFactor k a ℓ * Mout ℓ R := by
        gcongr
        exact hMout_nonneg ℓ hℓ R hR
    _ = k ^ 2 * Z * regFactor k a ℓ * (R * ‖hankel1 j y ℓ (k * R)‖) := by rw [hout]
    _ ≤ k ^ 2 * Z * regFactor k a ℓ *
          (R * (Real.exp (2 * (k * R) ^ 2) * ((2 * ℓ - 1)‼ : ℝ) / (k * R) ^ (ℓ + 1))) := by
        have := regFactor_nonneg k a hk ha ℓ
        gcongr
    _ = k * Z * a ^ ((3 : ℝ) / 2) * Real.exp (2 * (k * R) ^ 2) /
          ((2 * ℓ + 1) * Real.sqrt (2 * ℓ + 3)) * (a / R) ^ ℓ :=
        chain_last k Z a R _ hk ha hR0 ℓ hℓ

/-- **Proposition (Lower Bound for the TE Singular Values)**, `prop:NFSVLowerTE`
(`eq:NFSVLowerTE`): for `R ≥ a` and `ℓ ∈ ℕ` with `(ka)² ≤ 2ℓ+3`,
`σ^TE_ℓ(R) ≥ k Z a^(3/2) / (2 (2ℓ+1) √(2ℓ+3)) · (a/R)^ℓ`. -/
theorem nfSVLowerTE (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (k Z a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (σ : ℕ → ℝ → ℝ) (Mreg : ℕ → ℝ) (Mout : ℕ → ℝ → ℝ)
    (hσ : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → σ ℓ R = k ^ 2 * Z * Mreg ℓ * Mout ℓ R)
    (hMout_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → 0 ≤ Mout ℓ R)
    (hMout : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R →
      Mout ℓ R ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2)
    (hMreg_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → 0 ≤ Mreg ℓ)
    (hMreg_lower : ∀ (ℓ : ℕ), 1 ≤ ℓ → (k * a) ^ 2 ≤ 2 * ℓ + 3 →
      1 / 4 * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2)) ≤
        Mreg ℓ ^ 2)
    (hZ : 0 < Z) (R : ℝ) (hR : a ≤ R) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hka : (k * a) ^ 2 ≤ 2 * ℓ + 3) :
    k * Z * a ^ ((3 : ℝ) / 2) / (2 * (2 * ℓ + 1) * Real.sqrt (2 * ℓ + 3)) * (a / R) ^ ℓ ≤
      σ ℓ R := by
  have hR0 : 0 < R := ha.trans_le hR
  have hx : 0 < k * R := mul_pos hk hR0
  -- `eq:NFSVMregLower`, `eq:NFSVNormMout` and the lower bound of `eq:NFSVHankel`.
  have hreg := mreg_ge k a (Mreg ℓ) hk ha ℓ (hMreg_nonneg ℓ hℓ) (hMreg_lower ℓ hℓ hka)
  have hout := mout_eq R _ (Mout ℓ R) hR0 (norm_nonneg _) (hMout_nonneg ℓ hℓ R hR)
    (hMout ℓ hℓ R hR)
  have hhank := (hankelBounds j y hsum ℓ (k * R) hx).1
  have hF := regFactor_nonneg k a hk ha ℓ
  -- The chain `eq:NFSVLowerTEChain`, read from right to left.
  calc k * Z * a ^ ((3 : ℝ) / 2) / (2 * (2 * ℓ + 1) * Real.sqrt (2 * ℓ + 3)) * (a / R) ^ ℓ
      = k ^ 2 * Z * (1 / 2 * regFactor k a ℓ) *
          (R * (1 * ((2 * ℓ - 1)‼ : ℝ) / (k * R) ^ (ℓ + 1))) := by
        rw [show k ^ 2 * Z * (1 / 2 * regFactor k a ℓ) *
            (R * (1 * ((2 * ℓ - 1)‼ : ℝ) / (k * R) ^ (ℓ + 1))) =
            1 / 2 * (k ^ 2 * Z * regFactor k a ℓ *
              (R * (1 * ((2 * ℓ - 1)‼ : ℝ) / (k * R) ^ (ℓ + 1)))) by ring,
          chain_last k Z a R 1 hk ha hR0 ℓ hℓ, mul_assoc (2 : ℝ) (2 * (ℓ : ℝ) + 1)]
        generalize (2 * (ℓ : ℝ) + 1) * Real.sqrt (2 * ℓ + 3) = q
        ring
    _ ≤ k ^ 2 * Z * (1 / 2 * regFactor k a ℓ) * (R * ‖hankel1 j y ℓ (k * R)‖) := by
        gcongr
        simpa using hhank
    _ = k ^ 2 * Z * (1 / 2 * regFactor k a ℓ) * Mout ℓ R := by rw [hout]
    _ ≤ k ^ 2 * Z * Mreg ℓ * Mout ℓ R := by
        gcongr
        exact hMout_nonneg ℓ hℓ R hR
    _ = σ ℓ R := (hσ ℓ hℓ R hR).symm

end Thesis
