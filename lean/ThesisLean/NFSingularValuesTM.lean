/-
Proposition (Upper Bound for the TM Singular Values), proofs/16_SingularValueBoundsNF.tex,
label `prop:NFSVBoundTM`.

Let `ℓ ∈ ℕ` and let `R ∈ ℝ` with `R ≥ a`.  Then
  `σ^TM_ℓ(R) ≤ Z √(5a / (2(2ℓ+1))) ((kR)² + 2ℓ) e^(2(kR)²) / (kR) · (a/R)^ℓ`.
                                                                        (`eq:NFSVBoundTM`)

Lemma (Positivity of the Singular Values), proofs/17_OptimalExponentNF.tex,
label `lem:NFSingularValuesPositive`.

Let `ℓ ∈ ℕ`.  Then the spherical Hankel function `h_ℓ^(1)` has no zero on the positive real
axis, and `σ^s_ℓ(R) ∈ ℝ_{>0}` for every `s ∈ {TE, TM}` and every `R ∈ ℝ` with `R ≥ a`.

Here `a, k, Z ∈ ℝ_{>0}` are the radius of the ball `B_a`, the wavenumber and the wave
impedance.  As in `ThesisLean/HankelBounds.lean`, the spherical Bessel functions are arbitrary
functions `j y : ℕ → ℝ → ℝ`, `h_ℓ^(1) = hankel1 j y ℓ = j_ℓ + i y_ℓ`, and the DLMF formulas
cited by the thesis are hypotheses:
* `hsum`: the sum formula of Olver et al. (10.49.17), (10.49.18),
  `j_ℓ(x)² + y_ℓ(x)² = ∑_{m=0}^ℓ s_m(ℓ+1/2) / x^(2m+2)` for `x > 0`
  (used through `Thesis.hankelBounds`, Lemma (Bounds for Spherical Hankel Functions),
  `lem:HankelBounds`, part (i), `eq:HankelBound`);
* `hrec`: the recurrence `eq:xf_derivative` of `lem:BesselRecurrence` for `h^(1)`,
  `(x h_ℓ^(1))'(x) = x h_{ℓ-1}^(1)(x) - ℓ h_ℓ^(1)(x)` for `ℓ ≥ 1`, `x > 0`
  (used through `Thesis.hankelDerivBound`, `lem:HankelBounds`, part (ii), `eq:HankelDerivBound`;
  only for the TM bound).

The results of other thesis statements that the proofs cite and that are not formalized in
Lean are taken as the following hypotheses (all collected in `rem:NFSVFormulas`).  The
singular values `σ^TE_ℓ(R)`, `σ^TM_ℓ(R)` and the norms of the outgoing multipoles are real
numbers; the regular multipoles `M^reg_ℓ`, `N^reg_ℓ` are elements of a normed space `E`
(the space of current densities).
* `eq:NFSVProduct` (= `eq:NF_sv_product` of `thm:NFSingularValues`):
  `σ^TE_ℓ(R) = k² Z ‖M^reg_ℓ‖ ‖M^out_ℓ‖`, `σ^TM_ℓ(R) = k² Z ‖N^reg_ℓ‖ ‖N^out_ℓ‖`.
* `eq:norm_M_out`, `eq:norm_N_out` of `lem:MultipoleNorms` (for `R = a` the defining convention
  of the notation of the sections): the outgoing norms are nonnegative and
  `‖M^out_ℓ‖² = R² |h_ℓ^(1)(kR)|²`,
  `‖N^out_ℓ‖² = (1/k²) (|d/dR [R h_ℓ^(1)(kR)]|² + ℓ(ℓ+1) |h_ℓ^(1)(kR)|²)`.
  The square roots `eq:NFSVNormMout`, `eq:NFSVNormNout` are derived in Lean.
* `eq:NregNormBound` of `prop:FFSingularValueBounds` (i):
  `‖N^reg_ℓ‖² ≤ 5/(2k²) · k^(2ℓ) a^(2ℓ+1) / ((2ℓ+1) ((2ℓ-1)!!)²)`.
  The square root `eq:NFSVNregUpper` is derived in Lean.
* `thm:NFSingularValues`: the regular multipoles are nonzero, `M^reg_ℓ ≠ 0`, `N^reg_ℓ ≠ 0`
  (only for the positivity lemma).

The chain rule `eq:NFSVChainRule`, `d/dR [R h_ℓ^(1)(kR)] = (x h_ℓ^(1))'(x)|_{x = kR}`, the
derivative bound `eq:NFSVHankelDeriv`, the root bound `eq:NFSVRootBound` and the whole
inequality chain `eq:NFSVBoundTMChain` are proved.
-/
import ThesisLean.HankelBounds

open Nat Complex

namespace Thesis

namespace NFSVTM

/-- The chain rule `eq:NFSVChainRule`: if `t ↦ t h_ℓ^(1)(t)` has the derivative `g'` at `kR`,
then `r ↦ r h_ℓ^(1)(kr)` has the derivative `g'` at `R`. -/
theorem chainRule (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (k R : ℝ) (hk : 0 < k) (g' : ℂ)
    (hg : HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) g' (k * R)) :
    HasDerivAt (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) g' R := by
  have hlin : HasDerivAt (fun r : ℝ => k * r) k R := by
    simpa using (hasDerivAt_id R).const_mul k
  have hcomp := (hg.scomp R hlin).const_mul ((k : ℂ)⁻¹)
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hfun : (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) =
      fun r : ℝ => (k : ℂ)⁻¹ * ((fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) ∘ fun r => k * r) r := by
    funext r
    simp only [Function.comp, ofReal_mul]
    field_simp
  rw [hfun]
  convert hcomp using 1
  rw [real_smul]
  field_simp

/-- The square root `eq:NFSVNormNout` of `eq:norm_N_out`: a nonnegative `n` with
`n² = (1/k²) S` is `n = (1/k) √S`. -/
theorem eq_div_sqrt (k n S : ℝ) (hk : 0 < k) (hn : 0 ≤ n) (h : n ^ 2 = 1 / k ^ 2 * S) :
    n = 1 / k * Real.sqrt S := by
  have hS : S = (k * n) ^ 2 := by
    rw [mul_pow, h]
    field_simp
  rw [hS, Real.sqrt_sq (by positivity)]
  field_simp

/-- The root bound `eq:NFSVRootBound`: `√((x² + ℓ)² + ℓ(ℓ+1)) ≤ x² + 2ℓ` for `ℓ ≥ 1`. -/
theorem rootBound (x : ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.sqrt ((x ^ 2 + ℓ) ^ 2 + ℓ * (ℓ + 1)) ≤ x ^ 2 + 2 * ℓ := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hdiff : (x ^ 2 + 2 * ℓ) ^ 2 - (x ^ 2 + ℓ) ^ 2 - ℓ * (ℓ + 1) =
      2 * ℓ * x ^ 2 + 2 * ℓ ^ 2 - ℓ := by ring
  have hnn : 0 ≤ 2 * (ℓ : ℝ) * x ^ 2 + 2 * ℓ ^ 2 - ℓ := by nlinarith [sq_nonneg x]
  rw [Real.sqrt_le_left (by positivity)]
  linarith

/-- The square root `eq:NFSVNregUpper` of `eq:NregNormBound`. -/
theorem nregUpper (a k : ℝ) (ha : 0 < a) (hk : 0 < k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (n : ℝ)
    (h : n ^ 2 ≤ 5 / (2 * k ^ 2) *
      (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * ((2 * ℓ - 1)‼ : ℝ) ^ 2))) :
    n ≤ Real.sqrt (5 * a / (2 * (2 * ℓ + 1))) * k ^ (ℓ - 1) * a ^ ℓ / ((2 * ℓ - 1)‼ : ℝ) := by
  set B := Real.sqrt (5 * a / (2 * (2 * ℓ + 1))) * k ^ (ℓ - 1) * a ^ ℓ / ((2 * ℓ - 1)‼ : ℝ)
  have hB : 0 ≤ B := by positivity
  have hB2 : B ^ 2 = 5 / (2 * k ^ 2) *
      (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * ((2 * ℓ - 1)‼ : ℝ) ^ 2)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
    have hD : (0 : ℝ) < ((2 * (1 + m) - 1)‼ : ℝ) := by positivity
    simp only [B, div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity), show 1 + m - 1 = m by omega]
    field_simp
    ring
  rw [← hB2] at h
  exact (abs_le_of_sq_le_sq' h hB).2

end NFSVTM

/-- **Proposition (Upper Bound for the TM Singular Values)**, `prop:NFSVBoundTM`
(`eq:NFSVBoundTM`).  The proof is the inequality chain `eq:NFSVBoundTMChain`. -/
theorem nfSVBoundTM (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t)
        ((x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x) x)
    (a k Z R : ℝ) (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (haR : a ≤ R)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    {E : Type*} [NormedAddCommGroup E] (Nreg : E) (σTM nNout : ℝ)
    -- `eq:NFSVProduct`
    (hσ : σTM = k ^ 2 * Z * ‖Nreg‖ * nNout)
    -- `eq:NregNormBound`
    (hNreg : ‖Nreg‖ ^ 2 ≤ 5 / (2 * k ^ 2) *
      (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * ((2 * ℓ - 1)‼ : ℝ) ^ 2)))
    -- `eq:norm_N_out`
    (hNout0 : 0 ≤ nNout)
    (hNout : nNout ^ 2 = 1 / k ^ 2 *
      (‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 +
        ℓ * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2)) :
    σTM ≤ Z * Real.sqrt (5 * a / (2 * (2 * ℓ + 1))) *
      ((k * R) ^ 2 + 2 * ℓ) * Real.exp (2 * (k * R) ^ 2) / (k * R) * (a / R) ^ ℓ := by
  have hR : 0 < R := ha.trans_le haR
  set x := k * R with hx_def
  have hx : 0 < x := mul_pos hk hR
  set D : ℝ := ((2 * ℓ - 1)‼ : ℝ) with hD_def
  have hD : 0 < D := by positivity
  set Ex := Real.exp (2 * x ^ 2)
  set dh := deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R
  set h := hankel1 j y ℓ x
  set c := Real.sqrt (5 * a / (2 * (2 * ℓ + 1)))
  -- `eq:NFSVHankel` (upper bound) and `eq:NFSVHankelDeriv` with the chain rule.
  have hH : ‖h‖ ≤ Ex * D / x ^ (ℓ + 1) := (hankelBounds j y hsum ℓ x hx).2.2
  have hdh : dh = deriv (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) x :=
    (NFSVTM.chainRule j y ℓ k R hk _ (hrec ℓ hℓ x hx)).deriv.trans (hrec ℓ hℓ x hx).deriv.symm
  have hHd : ‖dh‖ ≤ (x ^ 2 + ℓ) * (Ex * D / x ^ (ℓ + 1)) := by
    rw [hdh, ← mul_div_assoc, ← mul_assoc]
    exact hankelDerivBound j y hsum hrec ℓ hℓ x hx
  -- `eq:NFSVNregUpper` and `eq:NFSVNormNout`.
  have hN1 : ‖Nreg‖ ≤ c * k ^ (ℓ - 1) * a ^ ℓ / D := NFSVTM.nregUpper a k ha hk ℓ hℓ _ hNreg
  have hN2 : nNout = 1 / k * Real.sqrt (‖dh‖ ^ 2 + ℓ * (ℓ + 1) * ‖h‖ ^ 2) :=
    NFSVTM.eq_div_sqrt k nNout _ hk hNout0 hNout
  set F := Ex * D / x ^ (ℓ + 1)
  have hF : 0 ≤ F := by positivity
  -- The square root bound in the fourth step of `eq:NFSVBoundTMChain`.
  have hsqrt : Real.sqrt (‖dh‖ ^ 2 + ℓ * (ℓ + 1) * ‖h‖ ^ 2) ≤
      Real.sqrt ((x ^ 2 + ℓ) ^ 2 + ℓ * (ℓ + 1)) * F := by
    rw [← Real.sqrt_sq hF, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : ‖dh‖ ^ 2 ≤ ((x ^ 2 + ℓ) * F) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hHd 2
    have h2 : ‖h‖ ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH 2
    have hl : (0 : ℝ) ≤ ℓ * (ℓ + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hl]
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hpre : 0 ≤ k ^ 2 * Z * (c * k ^ (ℓ - 1) * a ^ ℓ / D) := by positivity
  calc σTM = k ^ 2 * Z * ‖Nreg‖ * nNout := hσ
    _ ≤ k ^ 2 * Z * (c * k ^ (ℓ - 1) * a ^ ℓ / D) * nNout := by gcongr
    _ = k ^ 2 * Z * (c * k ^ (ℓ - 1) * a ^ ℓ / D) *
          (1 / k * Real.sqrt (‖dh‖ ^ 2 + ℓ * (ℓ + 1) * ‖h‖ ^ 2)) := by rw [hN2]
    _ ≤ k ^ 2 * Z * (c * k ^ (ℓ - 1) * a ^ ℓ / D) *
          (1 / k * (Real.sqrt ((x ^ 2 + ℓ) ^ 2 + ℓ * (ℓ + 1)) * F)) := by gcongr
    _ ≤ k ^ 2 * Z * (c * k ^ (ℓ - 1) * a ^ ℓ / D) * (1 / k * ((x ^ 2 + 2 * ℓ) * F)) := by
          gcongr
          exact NFSVTM.rootBound x ℓ hℓ
    _ = Z * c * (x ^ 2 + 2 * ℓ) * Ex / x * (a / R) ^ ℓ := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓ
          have hR0 : R ≠ 0 := hR.ne'
          have hk0 : k ≠ 0 := hk.ne'
          simp only [F, hx_def, show 1 + m - 1 = m by omega, div_pow]
          field_simp
          ring

/-- **Lemma (Positivity of the Singular Values)**, `lem:NFSingularValuesPositive`:
`h_ℓ^(1)` has no zero on the positive real axis (`eq:NFClassHankelPositive`), and
`σ^TE_ℓ(R) > 0`, `σ^TM_ℓ(R) > 0` (`eq:NFClassOutNormsPositive`). -/
theorem nfSingularValuesPositive (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (a k Z R : ℝ) (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (haR : a ≤ R)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    {E : Type*} [NormedAddCommGroup E] (Mreg Nreg : E) (σTE σTM nMout nNout : ℝ)
    -- `thm:NFSingularValues`: the regular multipoles are nonzero
    (hM : Mreg ≠ 0) (hN : Nreg ≠ 0)
    -- `eq:NFSVProduct`
    (hσTE : σTE = k ^ 2 * Z * ‖Mreg‖ * nMout)
    (hσTM : σTM = k ^ 2 * Z * ‖Nreg‖ * nNout)
    -- `eq:norm_M_out`
    (hMout0 : 0 ≤ nMout) (hMout : nMout ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2)
    -- `eq:norm_N_out`
    (hNout0 : 0 ≤ nNout)
    (hNout : nNout ^ 2 = 1 / k ^ 2 *
      (‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 +
        ℓ * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2)) :
    (∀ x : ℝ, 0 < x → hankel1 j y ℓ x ≠ 0) ∧ 0 < σTE ∧ 0 < σTM := by
  -- Zeros of the Hankel function (`eq:NFClassHankelPositive`).
  have hpos : ∀ x : ℝ, 0 < x → 0 < ‖hankel1 j y ℓ x‖ := fun x hx =>
    lt_of_lt_of_le (by positivity) (hankelBounds j y hsum ℓ x hx).1
  refine ⟨fun x hx => norm_pos_iff.mp (hpos x hx), ?_, ?_⟩
  · -- `‖M^out_ℓ‖ = R |h_ℓ^(1)(kR)| > 0` (`eq:NFSVNormMout`).
    have hR : 0 < R := ha.trans_le haR
    have hMout' : nMout = R * ‖hankel1 j y ℓ (k * R)‖ := by
      rw [← Real.sqrt_sq hMout0, hMout, ← mul_pow, Real.sqrt_sq (by positivity)]
    have : 0 < nMout := by
      rw [hMout']
      exact mul_pos hR (hpos _ (mul_pos hk hR))
    rw [hσTE]
    have := norm_pos_iff.mpr hM
    positivity
  · -- `‖N^out_ℓ‖ ≥ √(ℓ(ℓ+1))/k |h_ℓ^(1)(kR)| > 0` (`eq:NFClassOutNormsPositive`).
    have hR : 0 < R := ha.trans_le haR
    have hh := hpos _ (mul_pos hk hR)
    have hl : (0 : ℝ) < ℓ * (ℓ + 1) := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      positivity
    have hsq : 0 < nNout ^ 2 := by
      rw [hNout]
      have : 0 < ℓ * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2 := by positivity
      have : 0 ≤ ‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 := by positivity
      positivity
    have : 0 < nNout := lt_of_le_of_ne hNout0 (by rintro rfl; simp at hsq)
    rw [hσTM]
    have := norm_pos_iff.mpr hN
    positivity

end Thesis
