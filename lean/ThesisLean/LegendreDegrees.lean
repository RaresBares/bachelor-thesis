/-
Lemma (Degrees of the θ-Factors), proofs/21_SphereQuadrature.tex, label `lem:ThetaDegrees`.

Let `ℓ, ℓ' ∈ ℕ₀` and let `m ∈ ℤ` with `|m| ≤ ℓ` and `|m| ≤ ℓ'`.  Then the three functions of
`t ∈ (-1, 1)` (`eq:ThetaTerms`)
  first term:  `(1-t²) dP_ℓ^m/dt(t) dP_{ℓ'}^m/dt(t)`,
  second term: `m²/(1-t²) P_ℓ^m(t) P_{ℓ'}^m(t)`,
  cross term:  `m d/dt (P_ℓ^m(t) P_{ℓ'}^m(t))`
coincide on `(-1, 1)` with polynomials of degree at most `ℓ+ℓ'`, `ℓ+ℓ'-2`, `ℓ+ℓ'-1`,
respectively (`eq:ThetaDegreeBounds`).

Lemma (Degree of the Components of `Φ_{ℓm}`), proofs/04_FFAdjVSH.tex (proof in
proofs/appendix/04_FFAdjVSH.tex), label `lem:PhiDegree`.

Let `ℓ ∈ ℕ`, `ℓ' ∈ ℕ₀` and `m ∈ {-ℓ, …, ℓ}`.  Then each Cartesian component of `Φ_{ℓm}` lies in
`span {Y_ℓ^{m-1}, Y_ℓ^m, Y_ℓ^{m+1}}` (`eq:PhiDegree_span`).  Consequently, for every `r̂ ∈ S²`,
  `∑_{m'=-ℓ'}^{ℓ'} Y_{ℓ'}^{m'}(r̂) ∫_{S²} Φ̂_{ℓm}(ŝ) Y_{ℓ'}^{m'*}(ŝ) dΩ(ŝ) = δ_{ℓℓ'} Φ̂_{ℓm}(r̂)`
(`eq:PhiDegree`), and `eq:PhiDegree` also holds with `Φ̂_{ℓm}` replaced by `Φ̂_{ℓm}^*` on both
sides.

Modelling.
* `lem:ThetaDegrees`: the Legendre polynomial `P_ℓ` (`eq:legendre`) and the derivative of order
  `m ≥ -ℓ` of `P_ℓ` (`eq:bg_legendre_derivative`) are Mathlib polynomials built from Rodrigues'
  formula (`legendre`, `legendreDeriv`), and the associated Legendre function (`eq:associated_legendre`)
  is the real function `assocLegendre ℓ m t = (-1)^m (1-t²)^{m/2} (d^m P_ℓ/dt^m)(t)` with the real
  power `(1-t²)^{m/2}` (for every `m ∈ ℤ`, as in `def:legendre`).  The derivatives in `eq:ThetaTerms`
  are Mathlib's `deriv`; "coincide on `(-1, 1)` with a polynomial of degree at most `n`" is
  `∃ p : ℝ[X], deg p ≤ n ∧ ∀ t ∈ (-1, 1), term(t) = p(t)`.  Since `ℓ+ℓ'-2` and `ℓ+ℓ'-1` may be
  negative and the zero polynomial has degree `-∞`, `deg p ≤ ℓ+ℓ'-2` is stated as
  `p = 0 ∨ natDegree p + 2 ≤ ℓ+ℓ'` and `deg p ≤ ℓ+ℓ'-1` as `p = 0 ∨ natDegree p + 1 ≤ ℓ+ℓ'`;
  `deg p ≤ ℓ+ℓ'` is `natDegree p ≤ ℓ+ℓ'`.  The theorem `thetaDegrees` is the statement;
  `thetaDegrees_quadrature` derives from it the (weaker, natural-subtraction) hypothesis
  `Thesis.QuadratureInnerProduct.ThetaDegrees assocLegendre` of `lem:SphereQuadrature`.
* `lem:PhiDegree`: as in `ThesisLean.QuadratureInnerProduct`, `S²` is `UnitSphere`, the spherical
  harmonics are arbitrary functions `Y : ℕ → ℤ → S² → ℂ`, the vector spherical harmonics are
  arbitrary functions `Φ : ℕ → ℤ → S² → ℂ³`, subject to the hypotheses below, and
  `Φ̂_{ℓm} = QuadratureInnerProduct.normalized Φ ℓ m = Φ_{ℓm} / √(ℓ(ℓ+1))` (`eq:vsh_normalized`).
  The components `L_x`, `L_y`, `L_z` of the angular momentum operator are arbitrary operators
  on functions `S² → ℂ` (no linearity is needed), and `L_± = L_x ± i L_y` (`eq:L_ladder`).  The
  surface measure `dΩ` is an arbitrary measure `μ` on `S²`, and the vector-valued integral in
  `eq:PhiDegree` is taken componentwise (as in the proof, "each component ... is integrated
  separately"), so `eq:PhiDegree` is stated for every Cartesian component `j`.

Assumptions (cited formulas and thesis statements without a Lean proof).
* Olver et al. (DLMF) (14.9.3), cited in the step "Preparation" of `lem:ThetaDegrees`
  (`NegativeOrder`): for `k ∈ {0, …, ℓ}` and `t ∈ (-1, 1)`,
  `P_ℓ^{-k}(t) = (-1)^k ((ℓ-k)!/(ℓ+k)!) P_ℓ^k(t)`.
* `def:YlmLargeOrder` (`LargeOrderZero`, `eq:PhiDegree_convention`): `Y_ℓ^{m'} = 0` for
  `|m'| > ℓ`.
* Jackson, `eq:L_action` (`LadderAction`), cited in the proof of `lem:FFAdjVSH`: for `|m| ≤ ℓ`,
  `L_+ Y_ℓ^m = A_ℓ^m Y_ℓ^{m+1}`, `L_- Y_ℓ^m = B_ℓ^m Y_ℓ^{m-1}`, `L_z Y_ℓ^m = m Y_ℓ^m` with
  `A_ℓ^m = √((ℓ-m)(ℓ+m+1))`, `B_ℓ^m = √((ℓ+m)(ℓ-m+1))`.
* `def:vsh` with `eq:L_definition` (`PhiAngularMomentum`; first line of
  `eq:Phi_angular_momentum`, derived in the proof of `lem:FFAdjVSH` from `eq:surface_gradient`
  and `def:angular_momentum`): for `ℓ ≥ 1`, `|m| ≤ ℓ`,
  `Φ_{ℓm} = r̂ × ∇_Ω Y_ℓ^m = i L Y_ℓ^m = i (L_x Y_ℓ^m, L_y Y_ℓ^m, L_z Y_ℓ^m)`.
* `lem:Ylm_orthonormal` (`Orthonormality`, `eq:Ylm_orthonormal`; Olver et al. (DLMF) §14.30):
  every `Y_ℓ^m` with `|m| ≤ ℓ` lies in `L²(S²)`, and
  `∫_{S²} Y_ℓ^m Y_{ℓ'}^{m'*} dΩ = δ_{ℓℓ'} δ_{mm'}`.
* Olver et al. (DLMF) (14.30.6) (`Conjugation`, `eq:PhiDegree_conjugation`): for `|m| ≤ ℓ`,
  `Y_ℓ^{m*} = (-1)^m Y_ℓ^{-m}`.

Everything else is proved: `lem:ThetaDegrees`: the agreement of `eq:legendre` and
`eq:bg_legendre_derivative`, the factorization `eq:LegendreFactor` (for `m ≥ 0` from the
definition, for `m < 0` from (14.9.3)), the degree bounds `eq:LegendreDegree` (each derivative
lowers the degree by at least one), the chain and product rule `eq:LegendreFactorChainRule`,
`eq:LegendreFactorDerivative` on `(-1, 1)`, the bound `eq:LegendreDerivativePolynomial`, the
three terms as polynomials (`eq:FirstTermZeroOrderDegree`, `eq:ThetaTermsPolynomial`) and their
degree bounds (`eq:ThetaTermsDegree`).  The cross term is treated for `m = 0` and `m ≠ 0` at
once, as `m d/dt ((1-t²)^{|m|} u_{ℓm} u_{ℓ'm})`.  `lem:PhiDegree`: `eq:L_cartesian`,
`eq:LY_components` and the span `eq:PhiDegree_span`; the inclusion of this span in the span of
the spherical harmonics of degree `ℓ` (`def:YlmLargeOrder`); the projection `eq:PhiDegree_projection`
for every linear combination of spherical harmonics of degree `ℓ`, including the existence of the
integrals (Hölder for two `L²` functions) and the linearity of the integral; and the
conjugation step.  The projection is applied to `Φ̂_{ℓm}` directly instead of via the
coefficient vectors `I^{ℓ,m}_{ℓ',m'}` (`eq:I_deltas`, `eq:kappa_L`) of the proof of
`lem:FFAdjVSH`; it is the same orthonormality computation.
-/
import ThesisLean.QuadratureInnerProduct

open Polynomial Finset MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Thesis

namespace LegendreDegrees

/-! ### Legendre polynomials and associated Legendre functions (`def:legendre`) -/

/-- The polynomial `(t² - 1)^ℓ` of Rodrigues' formula `eq:legendre`. -/
noncomputable def rodrigues (ℓ : ℕ) : ℝ[X] := (X ^ 2 - 1) ^ ℓ

/-- The derivative of order `m ∈ ℤ`, `m ≥ -ℓ`, of `P_ℓ` (`eq:bg_legendre_derivative`):
`(1 / (2^ℓ ℓ!)) d^{ℓ+m}/dt^{ℓ+m} (t² - 1)^ℓ`. -/
noncomputable def legendreDeriv (ℓ : ℕ) (m : ℤ) : ℝ[X] :=
  C (1 / (2 ^ ℓ * (ℓ.factorial : ℝ))) * derivative^[(ℓ + m).toNat] (rodrigues ℓ)

/-- The Legendre polynomial `P_ℓ` (`eq:legendre`). -/
noncomputable def legendre (ℓ : ℕ) : ℝ[X] := legendreDeriv ℓ 0

/-- The associated Legendre function `P_ℓ^m(t) = (-1)^m (1-t²)^{m/2} d^m/dt^m P_ℓ(t)`
(`eq:associated_legendre`). -/
noncomputable def assocLegendre (ℓ : ℕ) (m : ℤ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (1 - t ^ 2) ^ ((m : ℝ) / 2) * (legendreDeriv ℓ m).eval t

/-- `eq:legendre` and `eq:bg_legendre_derivative` agree: for `k ∈ ℕ₀`, `legendreDeriv ℓ k` is the
`k`-th derivative of the Legendre polynomial `P_ℓ`. -/
theorem legendreDeriv_natCast (ℓ k : ℕ) :
    legendreDeriv ℓ k = derivative^[k] (legendre ℓ) := by
  have h : ((ℓ : ℤ) + (k : ℤ)).toNat = k + ((ℓ : ℤ) + 0).toNat := by omega
  rw [legendre, legendreDeriv, legendreDeriv, iterate_derivative_C_mul, h,
    Function.iterate_add_apply]

/-- `natDegree (1 - t²) ≤ 2`. -/
theorem natDegree_one_sub_sq : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
  refine (natDegree_sub_le _ _).trans ?_
  simp

/-- `natDegree (1 - t²)^j ≤ 2j`. -/
theorem natDegree_one_sub_sq_pow (j : ℕ) : ((1 - X ^ 2 : ℝ[X]) ^ j).natDegree ≤ 2 * j :=
  natDegree_pow_le.trans (by have := natDegree_one_sub_sq; nlinarith)

/-- `eq:LegendreDegree`: each derivative lowers the degree by at least one, so the derivative of
order `k` of `P_ℓ` has degree at most `2ℓ - (ℓ + k) = ℓ - k`. -/
theorem natDegree_legendreDeriv (ℓ k : ℕ) : (legendreDeriv ℓ k).natDegree ≤ ℓ - k := by
  have h1 : (rodrigues ℓ).natDegree ≤ 2 * ℓ := by
    refine natDegree_pow_le.trans ?_
    have : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
    nlinarith
  refine (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans ?_)
  have : ((ℓ : ℤ) + (k : ℤ)).toNat = ℓ + k := by omega
  rw [this]
  omega

/-- `deg P_ℓ ≤ ℓ` (first part of `eq:LegendreDegree`). -/
theorem natDegree_legendre (ℓ : ℕ) : (legendre ℓ).natDegree ≤ ℓ := by
  have h := natDegree_legendreDeriv ℓ 0
  rw [Nat.cast_zero, Nat.sub_zero] at h
  exact h

/-- Olver et al. (DLMF) (14.9.3) for integer order: for `k ∈ {0, …, ℓ}` and `t ∈ (-1, 1)`,
`P_ℓ^{-k}(t) = (-1)^k ((ℓ-k)! / (ℓ+k)!) P_ℓ^k(t)`. -/
def NegativeOrder : Prop :=
  ∀ ℓ k : ℕ, k ≤ ℓ → ∀ t ∈ Ioo (-1 : ℝ) 1,
    assocLegendre ℓ (-(k : ℤ)) t =
      (-1 : ℝ) ^ k * (((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)) * assocLegendre ℓ k t

/-- `eq:LegendreFactor` with `eq:LegendreDegree`: for `|m| ≤ ℓ` there is a polynomial
`u_{ℓm} = c_{ℓm} d^{|m|} P_ℓ / dt^{|m|}` of degree at most `ℓ - |m|` with
`P_ℓ^m(t) = (1-t²)^{|m|/2} u_{ℓm}(t)` on `(-1, 1)`. -/
theorem legendre_factor (hneg : NegativeOrder) (ℓ : ℕ) (m : ℤ) (hm : |m| ≤ ℓ) :
    ∃ c : ℝ, ∀ t ∈ Ioo (-1 : ℝ) 1, assocLegendre ℓ m t =
      (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) * (C c * derivative^[m.natAbs] (legendre ℓ)).eval t := by
  -- order `k = |m| ≥ 0`, by the definition `eq:associated_legendre`
  have hpos : ∀ k : ℕ, ∀ t, assocLegendre ℓ k t =
      (1 - t ^ 2) ^ ((k : ℝ) / 2) * (C ((-1 : ℝ) ^ k) * derivative^[k] (legendre ℓ)).eval t := by
    intro k t
    rw [assocLegendre, eval_mul, eval_C, ← legendreDeriv_natCast, zpow_natCast]
    push_cast
    ring
  rcases le_or_gt 0 m with h0 | h0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨(-1) ^ k, fun t _ => by simpa using hpos k t⟩
  · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat h0.le
    subst hk
    have hkℓ : k ≤ ℓ := by
      have : |(-(k : ℤ))| = k := by simp
      omega
    refine ⟨(-1) ^ k * (((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)) * (-1) ^ k,
      fun t ht => ?_⟩
    rw [hneg ℓ k hkℓ t ht, hpos k t]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, eval_mul, eval_C]
    ring

/-! ### Polynomial degree rules -/

/-- `deg ((1-t²) u') ≤ n + 1` if `deg u ≤ n` (the degree count of `eq:FirstTermZeroOrderDegree`
and `eq:LegendreDerivativePolynomial`; if `u` is constant, then `u' = 0`). -/
theorem natDegree_one_sub_sq_mul_derivative (u : ℝ[X]) (n : ℕ) (hu : u.natDegree ≤ n) :
    ((1 - X ^ 2) * derivative u).natDegree ≤ n + 1 := by
  by_cases h0 : u.natDegree = 0
  · simp [derivative_of_natDegree_zero h0]
  · have h1 := natDegree_derivative_lt h0
    refine natDegree_mul_le.trans ?_
    have := natDegree_one_sub_sq
    omega

/-- `eq:LegendreDerivativePolynomial`: `v = (1-t²) u' - k t u` has degree at most `n + 1` if
`deg u ≤ n`. -/
theorem natDegree_vPoly (u : ℝ[X]) (k n : ℕ) (hu : u.natDegree ≤ n) :
    ((1 - X ^ 2) * derivative u - C (k : ℝ) * X * u).natDegree ≤ n + 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_one_sub_sq_mul_derivative u n hu) ?_)
  refine natDegree_mul_le.trans ?_
  have : (C (k : ℝ) * X : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  omega

/-! ### Derivatives on `(-1, 1)` -/

/-- A function that coincides on `(-1, 1)` with `g` has the same derivative there. -/
theorem deriv_congr_Ioo {f g : ℝ → ℝ} (h : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = g t) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : deriv f t = deriv g t :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h)

/-- `eq:LegendreFactorChainRule` and `eq:LegendreFactorDerivative`: on `(-1, 1)`,
`d/dt ((1-t²)^{k/2} u(t)) = (1-t²)^{k/2-1} v(t)` with `v = (1-t²) u' - k t u`. -/
theorem hasDerivAt_factor (k : ℕ) (u : ℝ[X]) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => (1 - x ^ 2) ^ ((k : ℝ) / 2) * u.eval x)
      ((1 - t ^ 2) ^ ((k : ℝ) / 2 - 1) *
        ((1 - X ^ 2) * derivative u - C (k : ℝ) * X * u).eval t) t := by
  have hs : 0 < 1 - t ^ 2 := by
    obtain ⟨h1, h2⟩ := ht
    nlinarith
  have h1 : HasDerivAt (fun x => 1 - x ^ 2) (-(2 * t)) t := by
    have := (hasDerivAt_pow 2 t).const_sub 1
    convert this using 1
    norm_num
  have h2 := (h1.rpow_const (p := (k : ℝ) / 2) (Or.inl hs.ne')).mul (Polynomial.hasDerivAt u t)
  convert h2 using 1
  have hsplit : (1 - t ^ 2) ^ ((k : ℝ) / 2) = (1 - t ^ 2) ^ ((k : ℝ) / 2 - 1) * (1 - t ^ 2) := by
    rw [Real.rpow_sub_one hs.ne']
    field_simp
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_C]
  rw [hsplit]
  ring

/-! ### Lemma (Degrees of the θ-Factors), `lem:ThetaDegrees` -/

/-- The three terms for two functions `f`, `g` that are `(1-t²)^{k/2}` times a polynomial of
degree at most `ℓ - k`, resp. `ℓ' - k`, on `(-1, 1)`, with `|m| = k`. -/
theorem thetaDegrees_of_factor (ℓ ℓ' : ℕ) (m : ℤ) (f g : ℝ → ℝ) (u w : ℝ[X])
    (hkℓ : m.natAbs ≤ ℓ) (hkℓ' : m.natAbs ≤ ℓ')
    (hu : u.natDegree ≤ ℓ - m.natAbs) (hw : w.natDegree ≤ ℓ' - m.natAbs)
    (hf : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) * u.eval t)
    (hg : ∀ t ∈ Ioo (-1 : ℝ) 1, g t = (1 - t ^ 2) ^ ((m.natAbs : ℝ) / 2) * w.eval t) :
    (∃ p : ℝ[X], p.natDegree ≤ ℓ + ℓ' ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 - t ^ 2) * deriv f t * deriv g t = p.eval t) ∧
    (∃ p : ℝ[X], (p = 0 ∨ p.natDegree + 2 ≤ ℓ + ℓ') ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
      (m : ℝ) ^ 2 / (1 - t ^ 2) * f t * g t = p.eval t) ∧
    (∃ p : ℝ[X], (p = 0 ∨ p.natDegree + 1 ≤ ℓ + ℓ') ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
      (m : ℝ) * deriv (fun x => f x * g x) t = p.eval t) := by
  set k := m.natAbs with hk
  have hs : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < 1 - t ^ 2 := by
    intro t ⟨h1, h2⟩
    nlinarith
  -- product of the two powers: `(1-t²)^{k/2} (1-t²)^{k/2} = (1-t²)^k`
  have hpow : ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 - t ^ 2) ^ ((k : ℝ) / 2) * (1 - t ^ 2) ^ ((k : ℝ) / 2) = (1 - t ^ 2) ^ k := by
    intro t ht
    rw [← Real.rpow_add (hs t ht), ← Real.rpow_natCast (1 - t ^ 2) k]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- first term
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · -- Case `m = 0`: `P_ℓ^0 = u`, first term `(1-t²) u' w'` (`eq:FirstTermZeroOrderDegree`)
      have hf' : ∀ t ∈ Ioo (-1 : ℝ) 1, f t = u.eval t := fun t ht => by
        rw [hf t ht, h0]; simp
      have hg' : ∀ t ∈ Ioo (-1 : ℝ) 1, g t = w.eval t := fun t ht => by
        rw [hg t ht, h0]; simp
      refine ⟨(1 - X ^ 2) * derivative u * derivative w, ?_, fun t ht => ?_⟩
      · rw [h0] at hu hw
        by_cases hu0 : u.natDegree = 0
        · simp [derivative_of_natDegree_zero hu0]
        by_cases hw0 : w.natDegree = 0
        · simp [derivative_of_natDegree_zero hw0]
        have h1 := natDegree_derivative_lt hu0
        have h2 := natDegree_derivative_lt hw0
        have h3 := natDegree_one_sub_sq
        refine natDegree_mul_le.trans ?_
        have := (natDegree_mul_le (p := 1 - X ^ 2) (q := derivative u))
        omega
      · rw [deriv_congr_Ioo hf' ht, deriv_congr_Ioo hg' ht, Polynomial.deriv, Polynomial.deriv]
        simp
    · -- Case `m ≠ 0`: first term `(1-t²)^{|m|-1} v_{ℓm} v_{ℓ'm}` (`eq:ThetaTermsPolynomial`)
      set v := (1 - X ^ 2) * derivative u - C (k : ℝ) * X * u
      set v' := (1 - X ^ 2) * derivative w - C (k : ℝ) * X * w
      refine ⟨(1 - X ^ 2) ^ (k - 1) * v * v', ?_, fun t ht => ?_⟩
      · -- `eq:ThetaTermsDegree`
        have h1 : v.natDegree ≤ ℓ - k + 1 := natDegree_vPoly u k (ℓ - k) hu
        have h2 : v'.natDegree ≤ ℓ' - k + 1 := natDegree_vPoly w k (ℓ' - k) hw
        have h3 := natDegree_one_sub_sq_pow (k - 1)
        refine natDegree_mul_le.trans ?_
        have := natDegree_mul_le (p := (1 - X ^ 2 : ℝ[X]) ^ (k - 1)) (q := v)
        omega
      · have hdf : deriv f t = (1 - t ^ 2) ^ ((k : ℝ) / 2 - 1) * v.eval t := by
          rw [deriv_congr_Ioo hf ht]; exact (hasDerivAt_factor k u ht).deriv
        have hdg : deriv g t = (1 - t ^ 2) ^ ((k : ℝ) / 2 - 1) * v'.eval t := by
          rw [deriv_congr_Ioo hg ht]; exact (hasDerivAt_factor k w ht).deriv
        have hp : (1 - t ^ 2) * ((1 - t ^ 2) ^ ((k : ℝ) / 2 - 1) *
            (1 - t ^ 2) ^ ((k : ℝ) / 2 - 1)) = (1 - t ^ 2) ^ (k - 1) := by
          rw [← Real.rpow_natCast (1 - t ^ 2) (k - 1), Nat.cast_sub (show 1 ≤ k from h0),
            ← Real.rpow_add (hs t ht)]
          conv_lhs => arg 1; rw [← Real.rpow_one (1 - t ^ 2)]
          rw [← Real.rpow_add (hs t ht)]
          congr 1
          push_cast
          ring
        rw [hdf, hdg]
        simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
        rw [← hp]
        ring
  · -- second term
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · -- Case `m = 0`: the second term vanishes
      have hm0 : m = 0 := Int.natAbs_eq_zero.mp h0
      exact ⟨0, Or.inl rfl, fun t _ => by simp [hm0]⟩
    · -- Case `m ≠ 0`: `m² (1-t²)^{|m|-1} u w` (`eq:ThetaTermsPolynomial`)
      refine ⟨C ((m : ℝ) ^ 2) * (1 - X ^ 2) ^ (k - 1) * u * w, ?_, fun t ht => ?_⟩
      · -- `eq:ThetaTermsDegree`
        right
        have h3 := natDegree_one_sub_sq_pow (k - 1)
        have h4 := natDegree_mul_le
          (p := C ((m : ℝ) ^ 2) * (1 - X ^ 2 : ℝ[X]) ^ (k - 1) * u) (q := w)
        have h5 := natDegree_mul_le (p := C ((m : ℝ) ^ 2) * (1 - X ^ 2 : ℝ[X]) ^ (k - 1)) (q := u)
        have h6 := natDegree_C_mul_le ((m : ℝ) ^ 2) ((1 - X ^ 2 : ℝ[X]) ^ (k - 1))
        omega
      · have hst := (hs t ht).ne'
        rw [hf t ht, hg t ht]
        have hk1 : (1 - t ^ 2) ^ k = (1 - t ^ 2) ^ (k - 1) * (1 - t ^ 2) := by
          rw [← pow_succ, Nat.sub_add_cancel h0]
        have hP := hpow t ht
        simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]
        calc (m : ℝ) ^ 2 / (1 - t ^ 2) * ((1 - t ^ 2) ^ ((k : ℝ) / 2) * eval t u) *
              ((1 - t ^ 2) ^ ((k : ℝ) / 2) * eval t w)
            = (m : ℝ) ^ 2 / (1 - t ^ 2) * ((1 - t ^ 2) ^ ((k : ℝ) / 2) *
                (1 - t ^ 2) ^ ((k : ℝ) / 2)) * eval t u * eval t w := by ring
          _ = (m : ℝ) ^ 2 * (1 - t ^ 2) ^ (k - 1) * ((1 - t ^ 2) / (1 - t ^ 2)) *
                eval t u * eval t w := by rw [hP, hk1]; ring
          _ = (m : ℝ) ^ 2 * (1 - t ^ 2) ^ (k - 1) * eval t u * eval t w := by
                rw [div_self hst, mul_one]
  · -- cross term: `m d/dt ((1-t²)^{|m|} u w)` (`eq:ThetaTermsPolynomial`)
    refine ⟨C (m : ℝ) * derivative ((1 - X ^ 2) ^ k * u * w), ?_, fun t ht => ?_⟩
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · -- Case `m = 0`: the cross term vanishes
        left
        have hm0 : m = 0 := Int.natAbs_eq_zero.mp h0
        simp [hm0]
      · -- `eq:ThetaTermsDegree`; differentiation lowers the degree by at least one
        right
        have h3 := natDegree_one_sub_sq_pow k
        have h4 := natDegree_mul_le (p := (1 - X ^ 2 : ℝ[X]) ^ k * u) (q := w)
        have h5 := natDegree_mul_le (p := (1 - X ^ 2 : ℝ[X]) ^ k) (q := u)
        have h6 := natDegree_derivative_le ((1 - X ^ 2 : ℝ[X]) ^ k * u * w)
        have h7 := natDegree_C_mul_le (m : ℝ) (derivative ((1 - X ^ 2 : ℝ[X]) ^ k * u * w))
        omega
    · have hfg : ∀ x ∈ Ioo (-1 : ℝ) 1, f x * g x = ((1 - X ^ 2) ^ k * u * w).eval x := by
        intro x hx
        rw [hf x hx, hg x hx]
        simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
        rw [← hpow x hx]
        ring
      rw [deriv_congr_Ioo hfg ht, Polynomial.deriv]
      simp

/-- **Lemma (Degrees of the θ-Factors)**, `lem:ThetaDegrees`.  For `ℓ, ℓ' ∈ ℕ₀` and `m ∈ ℤ` with
`|m| ≤ ℓ` and `|m| ≤ ℓ'`, the first term, the second term and the cross term
(`eq:ThetaTerms`) coincide on `(-1, 1)` with polynomials of degree at most
`ℓ+ℓ'`, `ℓ+ℓ'-2`, `ℓ+ℓ'-1` (`eq:ThetaDegreeBounds`). -/
theorem thetaDegrees
    -- Olver et al. (DLMF) (14.9.3)
    (hneg : NegativeOrder)
    (ℓ ℓ' : ℕ) (m : ℤ) (hm : |m| ≤ ℓ) (hm' : |m| ≤ ℓ') :
    (∃ p : ℝ[X], p.natDegree ≤ ℓ + ℓ' ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 - t ^ 2) * deriv (assocLegendre ℓ m) t * deriv (assocLegendre ℓ' m) t = p.eval t) ∧
    (∃ p : ℝ[X], (p = 0 ∨ p.natDegree + 2 ≤ ℓ + ℓ') ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
      (m : ℝ) ^ 2 / (1 - t ^ 2) * assocLegendre ℓ m t * assocLegendre ℓ' m t = p.eval t) ∧
    (∃ p : ℝ[X], (p = 0 ∨ p.natDegree + 1 ≤ ℓ + ℓ') ∧ ∀ t ∈ Ioo (-1 : ℝ) 1,
      (m : ℝ) * deriv (fun x => assocLegendre ℓ m x * assocLegendre ℓ' m x) t = p.eval t) := by
  have habs : |m| = (m.natAbs : ℤ) := Int.abs_eq_natAbs m
  have hkℓ : m.natAbs ≤ ℓ := by omega
  have hkℓ' : m.natAbs ≤ ℓ' := by omega
  -- Preparation (`eq:LegendreFactor`, `eq:LegendreDegree`)
  obtain ⟨c, hc⟩ := legendre_factor hneg ℓ m hm
  obtain ⟨c', hc'⟩ := legendre_factor hneg ℓ' m hm'
  have hdeg : ∀ (n : ℕ) (a : ℝ), (C a * derivative^[m.natAbs] (legendre n)).natDegree ≤
      n - m.natAbs := fun n a => by
    rw [← legendreDeriv_natCast]
    exact (natDegree_C_mul_le _ _).trans (natDegree_legendreDeriv n _)
  exact thetaDegrees_of_factor ℓ ℓ' m _ _ _ _ hkℓ hkℓ' (hdeg ℓ c) (hdeg ℓ' c') hc hc'

/-- `lem:ThetaDegrees` in the form `Thesis.QuadratureInnerProduct.ThetaDegrees`, the hypothesis
of `Thesis.QuadratureInnerProduct.sphereQuadrature`, for the associated Legendre functions of
`def:legendre`. -/
theorem thetaDegrees_quadrature (hneg : NegativeOrder) :
    QuadratureInnerProduct.ThetaDegrees assocLegendre :=
  fun ℓ ℓ' m hm hm' => by
    obtain ⟨⟨p₁, h₁, e₁⟩, ⟨p₂, h₂, e₂⟩, ⟨p₃, h₃, e₃⟩⟩ := thetaDegrees hneg ℓ ℓ' m hm hm'
    refine ⟨⟨p₁, h₁, e₁⟩, ⟨p₂, ?_, e₂⟩, ⟨p₃, ?_, e₃⟩⟩
    · rcases h₂ with rfl | h₂
      · simp
      · omega
    · rcases h₃ with rfl | h₃
      · simp
      · omega

/-! ### Lemma (Degree of the Components of `Φ_{ℓm}`), `lem:PhiDegree` -/

section PhiDegree

open SphereSampling Complex

/-- Operators acting on functions on `S²` (the components `L_x`, `L_y`, `L_z` of the angular
momentum operator `L`, `def:angular_momentum`). -/
abbrev Op : Type := (UnitSphere → ℂ) → (UnitSphere → ℂ)

/-- The ladder operator `L_+ = L_x + i L_y` (`eq:L_ladder`). -/
def ladderPlus (Lx Ly : Op) : Op := fun f r => Lx f r + I * Ly f r

/-- The ladder operator `L_- = L_x - i L_y` (`eq:L_ladder`). -/
def ladderMinus (Lx Ly : Op) : Op := fun f r => Lx f r - I * Ly f r

/-- `A_ℓ^m = √((ℓ-m)(ℓ+m+1))` (`eq:L_action`). -/
noncomputable def coeffA (ℓ : ℕ) (m : ℤ) : ℂ :=
  (Real.sqrt (((ℓ : ℝ) - m) * ((ℓ : ℝ) + m + 1)) : ℂ)

/-- `B_ℓ^m = √((ℓ+m)(ℓ-m+1))` (`eq:L_action`). -/
noncomputable def coeffB (ℓ : ℕ) (m : ℤ) : ℂ :=
  (Real.sqrt (((ℓ : ℝ) + m) * ((ℓ : ℝ) - m + 1)) : ℂ)

/-- `def:YlmLargeOrder` (`eq:PhiDegree_convention`): `Y_ℓ^{m'} = 0` for `|m'| > ℓ`. -/
def LargeOrderZero (Y : ℕ → ℤ → UnitSphere → ℂ) : Prop :=
  ∀ (ℓ : ℕ) (m : ℤ), (ℓ : ℤ) < |m| → Y ℓ m = 0

/-- Jackson (`eq:L_action`): `L_+ Y_ℓ^m = A_ℓ^m Y_ℓ^{m+1}`, `L_- Y_ℓ^m = B_ℓ^m Y_ℓ^{m-1}`,
`L_z Y_ℓ^m = m Y_ℓ^m` for `|m| ≤ ℓ`. -/
def LadderAction (Lx Ly Lz : Op) (Y : ℕ → ℤ → UnitSphere → ℂ) : Prop :=
  ∀ (ℓ : ℕ) (m : ℤ), |m| ≤ ℓ →
    ladderPlus Lx Ly (Y ℓ m) = coeffA ℓ m • Y ℓ (m + 1) ∧
    ladderMinus Lx Ly (Y ℓ m) = coeffB ℓ m • Y ℓ (m - 1) ∧
    Lz (Y ℓ m) = (m : ℂ) • Y ℓ m

/-- `def:vsh` with `eq:L_definition` (first line of `eq:Phi_angular_momentum`, multiplied by
`√(ℓ(ℓ+1))`): `Φ_{ℓm} = r̂ × ∇_Ω Y_ℓ^m = i L Y_ℓ^m`, componentwise in the Cartesian basis. -/
def PhiAngularMomentum (Lx Ly Lz : Op) (Y : ℕ → ℤ → UnitSphere → ℂ)
    (Φ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) : Prop :=
  ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ ℓ → ∀ r,
    Φ ℓ m r 0 = I * Lx (Y ℓ m) r ∧ Φ ℓ m r 1 = I * Ly (Y ℓ m) r ∧ Φ ℓ m r 2 = I * Lz (Y ℓ m) r

/-- `lem:Ylm_orthonormal` (`eq:Ylm_orthonormal`; Olver et al. (DLMF) §14.30): the spherical
harmonics are elements of `L²(S²)` and `∫_{S²} Y_ℓ^m Y_{ℓ'}^{m'*} dΩ = δ_{ℓℓ'} δ_{mm'}`. -/
def Orthonormality (μ : Measure UnitSphere) (Y : ℕ → ℤ → UnitSphere → ℂ) : Prop :=
  (∀ (ℓ : ℕ) (m : ℤ), |m| ≤ ℓ → MemLp (Y ℓ m) 2 μ) ∧
  ∀ (ℓ ℓ' : ℕ) (m m' : ℤ), |m| ≤ ℓ → |m'| ≤ ℓ' →
    ∫ r, Y ℓ m r * conj (Y ℓ' m' r) ∂μ = if ℓ = ℓ' ∧ m = m' then 1 else 0

/-- Olver et al. (DLMF) (14.30.6) (`eq:PhiDegree_conjugation`): `Y_ℓ^{m*} = (-1)^m Y_ℓ^{-m}`. -/
def Conjugation (Y : ℕ → ℤ → UnitSphere → ℂ) : Prop :=
  ∀ (ℓ : ℕ) (m : ℤ), |m| ≤ ℓ → ∀ r, conj (Y ℓ m r) = (-1 : ℂ) ^ m * Y ℓ (-m) r

variable {Lx Ly Lz : Op} {Y : ℕ → ℤ → UnitSphere → ℂ}
  {Φ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)} {μ : Measure UnitSphere}

/-- The spherical harmonics of degree `ℓ`, `{Y_ℓ^μ : |μ| ≤ ℓ}`. -/
def degreeSet (Y : ℕ → ℤ → UnitSphere → ℂ) (ℓ : ℕ) : Set (UnitSphere → ℂ) :=
  Y ℓ '' {n | |n| ≤ (ℓ : ℤ)}

/-- `eq:L_cartesian`, `eq:LY_components` and `eq:Phi_angular_momentum`: each Cartesian component
of `Φ_{ℓm}` lies in `span {Y_ℓ^{m-1}, Y_ℓ^m, Y_ℓ^{m+1}}`. -/
theorem phi_component_mem_span (hlad : LadderAction Lx Ly Lz Y)
    (hΦ : PhiAngularMomentum Lx Ly Lz Y Φ) (ℓ : ℕ) (m : ℤ) (hℓ : 1 ≤ ℓ) (hm : |m| ≤ ℓ)
    (j : Fin 3) :
    (fun r => Φ ℓ m r j) ∈
      Submodule.span ℂ ({Y ℓ (m - 1), Y ℓ m, Y ℓ (m + 1)} : Set (UnitSphere → ℂ)) := by
  obtain ⟨hp, hmn, hz⟩ := hlad ℓ m hm
  set S := Submodule.span ℂ ({Y ℓ (m - 1), Y ℓ m, Y ℓ (m + 1)} : Set (UnitSphere → ℂ))
  have hmem1 : Y ℓ (m - 1) ∈ S := Submodule.subset_span (by simp)
  have hmem2 : Y ℓ m ∈ S := Submodule.subset_span (by simp)
  have hmem3 : Y ℓ (m + 1) ∈ S := Submodule.subset_span (by simp)
  -- the two ladder relations at a point
  have h1 : ∀ r, Lx (Y ℓ m) r + I * Ly (Y ℓ m) r = coeffA ℓ m * Y ℓ (m + 1) r := fun r => by
    simpa [ladderPlus] using congrFun hp r
  have h2 : ∀ r, Lx (Y ℓ m) r - I * Ly (Y ℓ m) r = coeffB ℓ m * Y ℓ (m - 1) r := fun r => by
    simpa [ladderMinus] using congrFun hmn r
  -- `x`-component: `i L_x Y = (i/2) (A Y_ℓ^{m+1} + B Y_ℓ^{m-1})`
  have c0 : (fun r => Φ ℓ m r 0) =
      (I / 2 * coeffA ℓ m) • Y ℓ (m + 1) + (I / 2 * coeffB ℓ m) • Y ℓ (m - 1) := by
    funext r
    rw [(hΦ ℓ m hℓ hm r).1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (I / 2) * h1 r + (I / 2) * h2 r
  -- `y`-component: `i L_y Y = (1/2) (A Y_ℓ^{m+1} - B Y_ℓ^{m-1})`
  have c1 : (fun r => Φ ℓ m r 1) =
      (1 / 2 * coeffA ℓ m) • Y ℓ (m + 1) - (1 / 2 * coeffB ℓ m) • Y ℓ (m - 1) := by
    funext r
    rw [(hΦ ℓ m hℓ hm r).2.1]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h1 r - (1 / 2 : ℂ) * h2 r
  -- `z`-component: `i L_z Y = i m Y_ℓ^m`
  have c2 : (fun r => Φ ℓ m r 2) = (I * m) • Y ℓ m := by
    funext r
    rw [(hΦ ℓ m hℓ hm r).2.2, hz]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  fin_cases j
  · exact c0 ▸ S.add_mem (S.smul_mem _ hmem3) (S.smul_mem _ hmem1)
  · exact c1 ▸ S.sub_mem (S.smul_mem _ hmem3) (S.smul_mem _ hmem1)
  · exact c2 ▸ S.smul_mem _ hmem2

/-- `span {Y_ℓ^{m-1}, Y_ℓ^m, Y_ℓ^{m+1}}` lies in the span of the spherical harmonics of degree
`ℓ`, because the spherical harmonics of order `|m'| > ℓ` vanish (`def:YlmLargeOrder`). -/
theorem span_three_le (hY0 : LargeOrderZero Y) (ℓ : ℕ) (m : ℤ) :
    Submodule.span ℂ ({Y ℓ (m - 1), Y ℓ m, Y ℓ (m + 1)} : Set (UnitSphere → ℂ)) ≤
      Submodule.span ℂ (degreeSet Y ℓ) := by
  rw [Submodule.span_le]
  have key : ∀ n : ℤ, Y ℓ n ∈ Submodule.span ℂ (degreeSet Y ℓ) := by
    intro n
    by_cases hn : |n| ≤ (ℓ : ℤ)
    · exact Submodule.subset_span ⟨n, hn, rfl⟩
    · rw [hY0 ℓ n (lt_of_not_ge hn)]
      exact Submodule.zero_mem _
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl <;> exact key _

/-- `eq:PhiDegree_projection`: for every linear combination `f` of the spherical harmonics of
degree `ℓ`, the integrals `∫ f Y_{ℓ'}^{m'*} dΩ` exist and
`∑_{m'=-ℓ'}^{ℓ'} Y_{ℓ'}^{m'}(r̂) ∫_{S²} f Y_{ℓ'}^{m'*} dΩ = δ_{ℓℓ'} f(r̂)`. -/
theorem projection (hON : Orthonormality μ Y) (ℓ ℓ' : ℕ) (f : UnitSphere → ℂ)
    (hf : f ∈ Submodule.span ℂ (degreeSet Y ℓ)) :
    (∀ m' : ℤ, |m'| ≤ ℓ' → Integrable (fun s => f s * conj (Y ℓ' m' s)) μ) ∧
    ∀ r, ∑ m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ', Y ℓ' m' r * ∫ s, f s * conj (Y ℓ' m' s) ∂μ =
      (if ℓ = ℓ' then 1 else 0) * f r := by
  have hIcc : ∀ m' : ℤ, m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ' ↔ |m'| ≤ ℓ' := fun m' => by
    rw [Finset.mem_Icc, abs_le]
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, hn, rfl⟩ := hg
    refine ⟨fun m' hm' => (hON.1 ℓ n hn).integrable_mul (hON.1 ℓ' m' hm').star, fun r => ?_⟩
    rw [Finset.sum_congr rfl (fun m' hm' => by rw [hON.2 ℓ ℓ' n m' hn ((hIcc m').1 hm')])]
    by_cases hl : ℓ = ℓ'
    · subst hl
      simp only [true_and, mul_ite, mul_one, mul_zero, ite_true]
      rw [Finset.sum_ite_eq]
      simp [(hIcc n).2 hn]
    · simp [hl]
  | zero => simp
  | add g h _ _ hg hh =>
    refine ⟨fun m' hm' => ?_, fun r => ?_⟩
    · have := (hg.1 m' hm').add (hh.1 m' hm')
      convert this using 1
      funext s
      simp [add_mul]
    · have e : ∀ m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ', ∫ s, (g + h) s * conj (Y ℓ' m' s) ∂μ =
          (∫ s, g s * conj (Y ℓ' m' s) ∂μ) + ∫ s, h s * conj (Y ℓ' m' s) ∂μ := by
        intro m' hm'
        rw [← integral_add (hg.1 m' ((hIcc m').1 hm')) (hh.1 m' ((hIcc m').1 hm'))]
        simp [add_mul]
      rw [Finset.sum_congr rfl (fun m' hm' => by rw [e m' hm'])]
      simp only [mul_add, Finset.sum_add_distrib, hg.2 r, hh.2 r, Pi.add_apply]
  | smul c g _ hg =>
    refine ⟨fun m' hm' => ?_, fun r => ?_⟩
    · simpa [mul_assoc] using (hg.1 m' hm').const_mul c
    · have e : ∀ m', ∫ s, (c • g) s * conj (Y ℓ' m' s) ∂μ =
          c * ∫ s, g s * conj (Y ℓ' m' s) ∂μ := by
        intro m'
        rw [← integral_const_mul]
        simp [mul_assoc]
      rw [Finset.sum_congr rfl (fun m' _ => by rw [e m'])]
      calc ∑ m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ', Y ℓ' m' r * (c * ∫ s, g s * conj (Y ℓ' m' s) ∂μ)
          = c * ∑ m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ',
              Y ℓ' m' r * ∫ s, g s * conj (Y ℓ' m' s) ∂μ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun m' _ => by ring)
        _ = (if ℓ = ℓ' then 1 else 0) * (c • g) r := by
            rw [hg.2 r]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring

/-- `eq:PhiDegree_conjugation`: the complex conjugate of a linear combination of the spherical
harmonics of degree `ℓ` is again such a linear combination. -/
theorem conj_mem_span (hconj : Conjugation Y) (ℓ : ℕ) (f : UnitSphere → ℂ)
    (hf : f ∈ Submodule.span ℂ (degreeSet Y ℓ)) :
    (fun r => conj (f r)) ∈ Submodule.span ℂ (degreeSet Y ℓ) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨n, hn, rfl⟩ := hg
    have : (fun r => conj (Y ℓ n r)) = ((-1 : ℂ) ^ n) • Y ℓ (-n) := by
      funext r
      rw [hconj ℓ n hn r]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨-n, by simpa using hn, rfl⟩)
  | zero =>
    convert Submodule.zero_mem (Submodule.span ℂ (degreeSet Y ℓ)) using 1
    funext r
    simp
  | add g h _ _ hg hh =>
    convert Submodule.add_mem _ hg hh using 1
    funext r
    simp
  | smul c g _ hg =>
    have : (fun r => conj ((c • g) r)) = conj c • fun r => conj (g r) := by
      funext r
      simp
    rw [this]
    exact Submodule.smul_mem _ _ hg

/-- **Lemma (Degree of the Components of `Φ_{ℓm}`)**, `lem:PhiDegree`.  Let `ℓ ∈ ℕ`,
`ℓ' ∈ ℕ₀` and `m ∈ {-ℓ, …, ℓ}`.  Then each Cartesian component of `Φ_{ℓm}` lies in
`span {Y_ℓ^{m-1}, Y_ℓ^m, Y_ℓ^{m+1}}` (`eq:PhiDegree_span`), and for every `r̂ ∈ S²`
(`eq:PhiDegree`, componentwise)
  `∑_{m'=-ℓ'}^{ℓ'} Y_{ℓ'}^{m'}(r̂) ∫_{S²} Φ̂_{ℓm}(ŝ) Y_{ℓ'}^{m'*}(ŝ) dΩ(ŝ) = δ_{ℓℓ'} Φ̂_{ℓm}(r̂)`,
and the same holds with `Φ̂_{ℓm}` replaced by `Φ̂_{ℓm}^*` on both sides.  Here
`Φ̂_{ℓm} = QuadratureInnerProduct.normalized Φ ℓ m = Φ_{ℓm} / √(ℓ(ℓ+1))` (`eq:vsh_normalized`). -/
theorem phiDegree
    -- `def:YlmLargeOrder`
    (hY0 : LargeOrderZero Y)
    -- Jackson, `eq:L_action`
    (hlad : LadderAction Lx Ly Lz Y)
    -- `def:vsh` with `eq:L_definition`
    (hΦ : PhiAngularMomentum Lx Ly Lz Y Φ)
    -- `lem:Ylm_orthonormal`
    (hON : Orthonormality μ Y)
    -- Olver et al. (DLMF) (14.30.6)
    (hconj : Conjugation Y)
    (ℓ ℓ' : ℕ) (m : ℤ) (hℓ : 1 ≤ ℓ) (hm : |m| ≤ ℓ) :
    (∀ j : Fin 3, (fun r => Φ ℓ m r j) ∈
      Submodule.span ℂ ({Y ℓ (m - 1), Y ℓ m, Y ℓ (m + 1)} : Set (UnitSphere → ℂ))) ∧
    (∀ (r : UnitSphere) (j : Fin 3),
      ∑ m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ',
          Y ℓ' m' r * ∫ s, QuadratureInnerProduct.normalized Φ ℓ m s j * conj (Y ℓ' m' s) ∂μ =
        (if ℓ = ℓ' then 1 else 0) * QuadratureInnerProduct.normalized Φ ℓ m r j) ∧
    (∀ (r : UnitSphere) (j : Fin 3),
      ∑ m' ∈ Finset.Icc (-(ℓ' : ℤ)) ℓ',
          Y ℓ' m' r *
            ∫ s, conj (QuadratureInnerProduct.normalized Φ ℓ m s j) * conj (Y ℓ' m' s) ∂μ =
        (if ℓ = ℓ' then 1 else 0) * conj (QuadratureInnerProduct.normalized Φ ℓ m r j)) := by
  -- Span: `eq:Phi_angular_momentum`, `eq:LY_components`
  have hspan := phi_component_mem_span hlad hΦ ℓ m hℓ hm
  -- each component of `Φ̂_{ℓm}`, a multiple of `Φ_{ℓm}`, is a combination of degree `ℓ`
  have hdeg : ∀ j : Fin 3, (fun r => QuadratureInnerProduct.normalized Φ ℓ m r j) ∈
      Submodule.span ℂ (degreeSet Y ℓ) := by
    intro j
    have h := Submodule.smul_mem _ (((1 / Real.sqrt (ℓ * (ℓ + 1)) : ℝ) : ℂ))
      (span_three_le hY0 ℓ m (hspan j))
    convert h using 1
    funext r
    simp [QuadratureInnerProduct.normalized]
  refine ⟨hspan, fun r j => (projection hON ℓ ℓ' _ (hdeg j)).2 r, fun r j => ?_⟩
  -- Complex conjugate (`eq:PhiDegree_conjugation`, `eq:PhiDegree_projection`)
  exact (projection hON ℓ ℓ' _ (conj_mem_span hconj ℓ _ (hdeg j))).2 r

end PhiDegree

end LegendreDegrees

end Thesis
