/-
Lemma (Exact Quadrature), proofs/21_SphereQuadrature.tex, label `lem:SphereQuadrature`.

Let `L ∈ ℕ`, and let `p̂_q` and `w_q` with `q ∈ {1, …, Q}` be the sampling points and weights
of Definition (Sampling Points and Weights), `def:SpherePoints`.  Then, for all `F, G ∈ V_L`,
  `∑_{q=1}^{Q} w_q G(p̂_q)^H F(p̂_q) = ∫_{S²} G^H F dΩ = ⟨F, G⟩_𝓕`.     (`eq:SphereQuadrature`)
The theorem also states, as its second conjunct, the step "Exactness for Two Vector Spherical
Harmonics" of the proof (`eq:QuadFourProducts`): for all `X, Y ∈ {Φ, Ψ}`, `1 ≤ ℓ, ℓ' ≤ L`,
`|m| ≤ ℓ`, `|m'| ≤ ℓ'`, `∫ X_{ℓm}^H Y_{ℓ'm'} dΩ = ∑_q w_q X_{ℓm}(p̂_q)^H Y_{ℓ'm'}(p̂_q)`.

Corollary (Discrete Inner Product), proofs/22_SphereInterpolation.tex,
label `cor:DiscreteInnerProduct`.

Let `L ∈ ℕ`, and let `p̂_q` and `w_q` be as above.  Then, for all `X, Y ∈ V_L`,
  `⟨X, Y⟩_𝓕 = ∑_{q=1}^{Q} w_q Y(p̂_q)^H X(p̂_q)`.                       (`eq:DiscreteInnerProduct`)

Modelling.
* As in `ThesisLean.SphereSampling`, the Gauss–Legendre nodes and weights of order `L+1` are
  arbitrary functions `node weight : Fin (L+1) → ℝ` (index `i ∈ {1, …, L+1}` shifted by one),
  the azimuth index `k ∈ {0, …, 2L}` is `k ∈ Fin (2L+1)`, `θ_i = polarAngle node i`,
  `φ_k = azimuth (2L+1) k`, `w_{ik} = samplingWeight weight i k`.  The single index `q`
  (`eq:SpherePointsSingleIndex`) is the pair `(i, k) ∈ Fin (L+1) × Fin (2L+1)`, so
  `∑_{q=1}^{Q}` is the sum over all these pairs (`quadSum`).
* `S²` is `UnitSphere` of `ThesisLean.SphereSampling`, and `spherePt θ φ ∈ S²` is the point with
  polar angle `θ` and azimuth `φ` (`eq:spherical_coords`).  The integral over `S²` is defined
  with the surface element `dΩ = sin θ dθ dφ` (`eq:surface_elements`) as the iterated integral
  `∫_{S²} f dΩ = ∫_0^π (∫_0^{2π} f(θ, φ) dφ) sin θ dθ` (`sphereIntegral`).
* Vectors of `ℂ³` are elements of `EuclideanSpace ℂ (Fin 3)`; `u^H v = ∑_j u_j^* v_j` is
  `herm u v`, and the inner product of the far-field space (`eq:ip_far_fields`) is
  `⟨F₁, F₂⟩_𝓕 = ∫_{S²} F₁ · F₂^* dΩ` (`farFieldInner`), with `F₁ · F₂^* = ∑_j F₁_j F₂_j^*`.
* The associated Legendre functions `P_ℓ^m` and the constants `N_{ℓm}` are arbitrary real
  functions `P : ℕ → ℤ → ℝ → ℝ` and `N : ℕ → ℤ → ℝ` (they are real by `rem:legendre_real` and
  `eq:Ylm`); `∂_θ P_ℓ^m(cos θ)` is `deriv (fun θ => P ℓ m (cos θ)) θ`.  The vector spherical
  harmonics `Φ_{ℓm}`, `Ψ_{ℓm}` (`def:vsh`) are arbitrary functions
  `Φ Ψ : ℕ → ℤ → S² → ℂ³` subject to the hypotheses below; the normalized ones are
  `Φ̂_{ℓm} = Φ_{ℓm} / √(ℓ(ℓ+1))`, `Ψ̂_{ℓm} = Ψ_{ℓm} / √(ℓ(ℓ+1))` (`eq:vsh_normalized`), and
  `V_L = bandLimited L Φ̂ Ψ̂` of `ThesisLean.SphereSampling`, the span of `Φ̂_{ℓm}`, `Ψ̂_{ℓm}`
  with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ` (`eq:BandLimited`).

Assumptions (results of other thesis statements that are not formalized in Lean).
* `lem:GaussLegendreExactness`, `eq:GaussLegendreNodes`: `∀ i, node i ∈ (-1, 1)`.
* `lem:GaussLegendreExactness` (`eq:GaussLegendreExactness` with `n = L+1`, i.e.
  `eq:GaussLegendreExactness`): `∫_{-1}^{1} u(t) dt = ∑_i weight_i u(node_i)` for every real polynomial
  `u` of degree at most `2(L+1) - 1`.
* `def:legendre` (`LegendreDifferentiable`): `P_ℓ^m` is differentiable on `(-1, 1)` (used for the substitution
  `∂_θ = -sin θ d/dt`, `eq:ThetaSubstitution`, and for the product rule).
* `lem:ThetaDegrees` (`ThetaDegrees`; `eq:ThetaTerms`, `eq:ThetaDegreeBounds`): for `ℓ, ℓ' ∈ ℕ₀` and `m ∈ ℤ` with
  `|m| ≤ ℓ`, `|m| ≤ ℓ'`, the first term `(1-t²) P_ℓ^m'(t) P_{ℓ'}^m'(t)`, the second term
  `m²/(1-t²) P_ℓ^m(t) P_{ℓ'}^m(t)` and the cross term `m d/dt (P_ℓ^m(t) P_{ℓ'}^m(t))` coincide on
  `(-1, 1)` with real polynomials of degree at most `ℓ+ℓ'`, `ℓ+ℓ'-2`, `ℓ+ℓ'-1`.
* `lem:vsh_components` (`PsiComponents`; first line of `eq:vsh_components`, i.e. `eq:QuadPsiComponents`,
  `eq:QuadComponentsDefinition`, which the proof derives from `def:spherical_harmonics` and
  `def:surface_gradient`): for `1 ≤ ℓ`, `|m| ≤ ℓ` and the point with polar angle `θ ∈ (0, π)`
  and azimuth `φ`, `Ψ_{ℓm} = a_{ℓm} θ̂ + b_{ℓm} φ̂` with
  `a_{ℓm} = N_{ℓm} e^{imφ} ∂_θ P_ℓ^m(cos θ)`, `b_{ℓm} = N_{ℓm} e^{imφ} (im / sin θ) P_ℓ^m(cos θ)`.
* `def:vsh` (`PhiCross`; `eq:vsh`): `Φ_{ℓm}(r̂) = r̂ × Ψ_{ℓm}(r̂)`.

Everything else is proved: the cross products `r̂ × θ̂ = φ̂`, `r̂ × φ̂ = -θ̂` and the components
of `Φ_{ℓm}` (`lem:vsh_components`), the products
(`eq:QuadProductsRelations`, `eq:QuadPsiPsi`, `eq:QuadPhiPsi`), the splitting into `φ`-part and
`θ`-part (`eq:QuadSplitIntegral`, `eq:QuadSplitSum`), the range of the frequency
(`eq:FrequencyRange`), the `φ`-part via `Thesis.azimuthExactness_sampling`
(`lem:AzimuthExactness`, `eq:PhiQuadratureExact`), the substitution `t = cos θ` and the
`θ`-part (`eq:ThetaFactorsPolynomial`, `eq:ThetaQuadratureExact`), the four products
(`eq:QuadFourProducts`), the linearity step (`eq:QuadBandLimitedExact`), and the second
equality of `eq:SphereQuadrature`.  The integrability needed for the linearity of the
integrals is proved as well.  Instead of the product formula `eq:QuadSplitIntegral`, the inner
`φ`-integral `∫_0^{2π} e^{ipφ} A(θ) dφ = 2π δ_{p0} A(θ)` is evaluated first (`quadExact_of_form`),
so that for `m ≠ m'` no integrability of `A(θ) sin θ` is needed.

The corollary is proved as in the thesis: `lem:SphereQuadrature` with `F = X` and `G = Y`.
-/
import ThesisLean.SphereSampling

open Finset Complex MeasureTheory intervalIntegral

namespace Thesis

namespace QuadratureInnerProduct

open SphereSampling

/-! ### Geometry of `S²` (`def:spherical_coords`) -/

/-- The point of `S²` with polar angle `θ` and azimuth `φ` (`eq:spherical_coords`). -/
noncomputable def spherePt (θ φ : ℝ) : UnitSphere :=
  ⟨sphericalPoint θ φ, mem_sphere_zero_iff_norm.mpr (norm_sphericalPoint θ φ)⟩

/-- The unit vector `r̂` at polar angle `θ` and azimuth `φ`, as a vector of `ℂ³`. -/
noncomputable def rHat (θ φ : ℝ) : Fin 3 → ℂ :=
  ![(Real.sin θ * Real.cos φ : ℝ), (Real.sin θ * Real.sin φ : ℝ), (Real.cos θ : ℝ)]

/-- The unit vector `θ̂` (`eq:spherical_basis`). -/
noncomputable def thetaHat (θ φ : ℝ) : Fin 3 → ℂ :=
  ![(Real.cos θ * Real.cos φ : ℝ), (Real.cos θ * Real.sin φ : ℝ), (-Real.sin θ : ℝ)]

/-- The unit vector `φ̂` (`eq:spherical_basis`). -/
noncomputable def phiHat (_θ φ : ℝ) : Fin 3 → ℂ :=
  ![(-Real.sin φ : ℝ), (Real.cos φ : ℝ), 0]

/-- `u^H v = ∑_j u_j^* v_j` for `u, v ∈ ℂ³`. -/
noncomputable def herm (u v : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  ∑ j, star (u j) * v j

/-- The integral over `S²` with `dΩ = sin θ dθ dφ` (`eq:surface_elements`). -/
noncomputable def sphereIntegral (f : UnitSphere → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ)) * Real.sin θ

/-- The inner product of the far-field space, `⟨F₁, F₂⟩_𝓕 = ∫_{S²} F₁ · F₂^* dΩ`
(`eq:ip_far_fields`). -/
noncomputable def farFieldInner (F₁ F₂ : UnitSphere → EuclideanSpace ℂ (Fin 3)) : ℂ :=
  sphereIntegral fun r => ∑ j, F₁ r j * star (F₂ r j)

/-- The sampling point `p̂_{ik}` as a point of `S²` (`eq:SpherePoints`). -/
noncomputable def samplePt {L : ℕ} (node : Fin (L + 1) → ℝ) (i : Fin (L + 1))
    (k : Fin (2 * L + 1)) : UnitSphere :=
  spherePt (polarAngle node i) (azimuth (2 * L + 1) k)

/-- The weighted sum `∑_{q=1}^{Q} w_q f(p̂_q)` over the sampling points, with `q = (i, k)`. -/
noncomputable def quadSum {L : ℕ} (node weight : Fin (L + 1) → ℝ) (f : UnitSphere → ℂ) : ℂ :=
  ∑ q : Fin (L + 1) × Fin (2 * L + 1),
    (samplingWeight weight q.1 q.2 : ℂ) * f (samplePt node q.1 q.2)

/-- The normalized vector spherical harmonics `X̂_{ℓm} = X_{ℓm} / √(ℓ(ℓ+1))`
(`eq:vsh_normalized`). -/
noncomputable def normalized (X : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) :
    ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3) :=
  fun ℓ m r => ((1 / Real.sqrt (ℓ * (ℓ + 1)) : ℝ) : ℂ) • X ℓ m r

/-- The component `a_{ℓm} = N_{ℓm} e^{imφ} ∂_θ P_ℓ^m(cos θ)` (`eq:QuadComponentsDefinition`). -/
noncomputable def compA (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ) (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  (N ℓ m : ℂ) * exp (I * m * φ) * ((deriv (fun x => P ℓ m (Real.cos x)) θ : ℝ) : ℂ)

/-- The component `b_{ℓm} = N_{ℓm} e^{imφ} (im / sin θ) P_ℓ^m(cos θ)`
(`eq:QuadComponentsDefinition`). -/
noncomputable def compB (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ) (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  (N ℓ m : ℂ) * exp (I * m * φ) * (I * m / Real.sin θ) * (P ℓ m (Real.cos θ) : ℂ)

/-! ### Geometric facts -/

/-- At the poles `θ = 0` and `θ = π`, the point does not depend on the azimuth. -/
theorem spherePt_pole (φ : ℝ) :
    spherePt 0 φ = spherePt 0 0 ∧ spherePt Real.pi φ = spherePt Real.pi 0 := by
  constructor <;>
  · apply Subtype.ext
    simp only [spherePt, sphericalPoint, Real.sin_zero, Real.sin_pi, zero_mul, Real.cos_zero,
      Real.sin_zero]

/-- The unit vector `r̂` of the point `spherePt θ φ`, as a vector of `ℂ³`. -/
theorem rHat_spherePt (θ φ : ℝ) :
    (fun i => (((spherePt θ φ : UnitSphere) : EuclideanSpace ℝ (Fin 3)) i : ℂ)) = rHat θ φ := by
  funext i
  fin_cases i <;> rfl

/-- `r̂ × θ̂ = φ̂` and `r̂ × φ̂ = -θ̂`. -/
theorem cross_rHat (θ φ : ℝ) :
    crossProduct (rHat θ φ) (thetaHat θ φ) = phiHat θ φ ∧
    crossProduct (rHat θ φ) (phiHat θ φ) = -thetaHat θ φ := by
  have hθ := Complex.sin_sq_add_cos_sq (θ : ℂ)
  have hφ := Complex.sin_sq_add_cos_sq (φ : ℂ)
  constructor <;> funext i <;> fin_cases i <;>
    simp [cross_apply, rHat, thetaHat, phiHat] <;>
    first
    | ring1
    | linear_combination (-Complex.sin φ) * hθ
    | linear_combination (Complex.cos φ) * hθ
    | linear_combination (Complex.sin θ) * hφ

/-- The pointwise product of two tangential vectors in the local basis:
`(α θ̂ + β φ̂)^H (γ θ̂ + δ φ̂) = α^* γ + β^* δ`, because `θ̂`, `φ̂` are orthonormal. -/
theorem herm_frame (θ φ : ℝ) (α β γ δ : ℂ) :
    herm (WithLp.toLp 2 (α • thetaHat θ φ + β • phiHat θ φ))
        (WithLp.toLp 2 (γ • thetaHat θ φ + δ • phiHat θ φ)) =
      star α * γ + star β * δ := by
  have hθ : ((Real.sin θ : ℂ)) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hφ : ((Real.sin φ : ℂ)) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  simp [herm, Fin.sum_univ_three, thetaHat, phiHat, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination (starRingEnd ℂ α * γ * (Real.cos θ : ℂ) ^ 2) * hφ +
    (starRingEnd ℂ α * γ) * hθ + (starRingEnd ℂ β * δ) * hφ

/-- `u^H v` is the inner product `⟪u, v⟫` of `EuclideanSpace ℂ (Fin 3)`. -/
theorem herm_eq_inner (u v : EuclideanSpace ℂ (Fin 3)) : herm u v = inner ℂ u v := by
  simp [herm, PiLp.inner_apply, mul_comm]

/-! ### Functions that the sampling points and weights integrate exactly -/

section Exact

variable {L : ℕ} (node weight : Fin (L + 1) → ℝ)

/-- `f` is integrated exactly by the sampling points and weights, together with the
integrability that the linearity of the iterated integral needs. -/
structure QuadExact (f : UnitSphere → ℂ) : Prop where
  inner_int : ∀ θ ∈ Set.Icc 0 Real.pi,
    IntervalIntegrable (fun φ => f (spherePt θ φ)) volume 0 (2 * Real.pi)
  outer_int : IntervalIntegrable
    (fun θ => (∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ)) * Real.sin θ) volume 0 Real.pi
  exact : sphereIntegral f = quadSum node weight f

theorem uIcc_zero_pi : Set.uIcc 0 Real.pi = Set.Icc 0 Real.pi :=
  Set.uIcc_of_le Real.pi_pos.le

theorem uIoc_zero_pi_subset : Set.uIoc 0 Real.pi ⊆ Set.Icc 0 Real.pi :=
  uIcc_zero_pi ▸ Set.uIoc_subset_uIcc

/-- Interval integrability from almost-everywhere equality on the interval. -/
theorem intervalIntegrable_of_ae {f g : ℝ → ℂ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff] at *
  exact hg.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (h.mono fun x hx hm =>
    (hx hm).symm))

/-- The zero function. -/
theorem quadExact_zero : QuadExact node weight fun _ => 0 := by
  refine ⟨fun _ _ => intervalIntegrable_const, ?_, ?_⟩
  · simp
  · simp [sphereIntegral, quadSum]

/-- Sums (linearity of the integral and of the quadrature sum). -/
theorem QuadExact.add {f g : UnitSphere → ℂ} (hf : QuadExact node weight f)
    (hg : QuadExact node weight g) : QuadExact node weight fun r => f r + g r := by
  have hin : ∀ θ ∈ Set.Icc 0 Real.pi,
      (∫ φ in (0 : ℝ)..2 * Real.pi, (f (spherePt θ φ) + g (spherePt θ φ))) * Real.sin θ =
        (∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ)) * Real.sin θ +
          (∫ φ in (0 : ℝ)..2 * Real.pi, g (spherePt θ φ)) * Real.sin θ := by
    intro θ hθ
    rw [integral_add (hf.inner_int θ hθ) (hg.inner_int θ hθ), add_mul]
  refine ⟨fun θ hθ => (hf.inner_int θ hθ).add (hg.inner_int θ hθ), ?_, ?_⟩
  · exact (hf.outer_int.add hg.outer_int).congr fun θ hθ =>
      (hin θ (uIoc_zero_pi_subset hθ)).symm
  · rw [sphereIntegral, integral_congr fun θ hθ => hin θ (uIcc_zero_pi ▸ hθ),
      integral_add hf.outer_int hg.outer_int, ← sphereIntegral, ← sphereIntegral, hf.exact,
      hg.exact]
    simp [quadSum, mul_add, sum_add_distrib]

/-- Multiples (linearity of the integral and of the quadrature sum). -/
theorem QuadExact.const_mul {f : UnitSphere → ℂ} (hf : QuadExact node weight f) (c : ℂ) :
    QuadExact node weight fun r => c * f r := by
  have hfun : (fun θ => (∫ φ in (0 : ℝ)..2 * Real.pi, c * f (spherePt θ φ)) * Real.sin θ) =
      fun θ => c * ((∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ)) * Real.sin θ) := by
    funext θ
    rw [intervalIntegral.integral_const_mul, mul_assoc]
  refine ⟨fun θ hθ => (hf.inner_int θ hθ).const_mul c, ?_, ?_⟩
  · rw [hfun]
    exact hf.outer_int.const_mul c
  · rw [sphereIntegral, hfun, intervalIntegral.integral_const_mul, ← sphereIntegral, hf.exact, quadSum, quadSum,
      mul_sum]
    refine sum_congr rfl fun q _ => ?_
    ring

/-- Finite linear combinations. -/
theorem QuadExact.sum {ι : Type*} (s : Finset ι) (f : ι → UnitSphere → ℂ)
    (hf : ∀ i ∈ s, QuadExact node weight (f i)) :
    QuadExact node weight fun r => ∑ i ∈ s, f i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using quadExact_zero node weight
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add node weight
      (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- The substitution `t = cos θ`: `∫_0^π u(cos θ) sin θ dθ = ∫_{-1}^{1} u(t) dt`. -/
theorem integral_poly_cos (u : Polynomial ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, u.eval (Real.cos θ) * Real.sin θ =
      ∫ t in (-1 : ℝ)..1, u.eval t := by
  have h := integral_comp_mul_deriv (a := 0) (b := Real.pi) (f := Real.cos)
    (f' := fun x => -Real.sin x) (g := fun t => u.eval t)
    (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn u.continuous
  simp only [Function.comp_def, Real.cos_zero, Real.cos_pi, mul_neg, intervalIntegral.integral_neg]
    at h
  rw [integral_symm (-1 : ℝ) 1] at h
  exact neg_inj.mp h

/-- **Exactness for one product** (`eq:QuadSplitIntegral`, `eq:QuadFourProducts`).
Let `f` have the form `e^{ipφ} A(θ)` for `θ ∈ (0, π)` with `|p| ≤ 2L`, and for `p = 0` let
`A(θ) = κ u(cos θ)` on `(0, π)` with a real polynomial `u` of degree at most `2(L+1) - 1`.
Then the sampling points and weights integrate `f` exactly. -/
theorem quadExact_of_form (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1)
    (hexact : ∀ u : Polynomial ℝ, u.natDegree ≤ 2 * (L + 1) - 1 →
      ∫ t in (-1 : ℝ)..1, u.eval t = ∑ j, weight j * u.eval (node j))
    (f : UnitSphere → ℂ) (p : ℤ) (A : ℝ → ℂ) (hp : |p| ≤ 2 * L)
    (hform : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ, f (spherePt θ φ) = exp (I * p * φ) * A θ)
    (hpoly : p = 0 → ∃ (κ : ℂ) (u : Polynomial ℝ), u.natDegree ≤ 2 * (L + 1) - 1 ∧
      ∀ θ ∈ Set.Ioo 0 Real.pi, A θ = κ * u.eval (Real.cos θ)) :
    QuadExact node weight f := by
  have hpi := Real.pi_pos
  -- Points of `(0, π]` other than `π` lie in `(0, π)`; `π` is a null set.
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ Real.pi := by
    simp [ae_iff, measure_singleton]
  have hIoo : ∀ θ, θ ≠ Real.pi → θ ∈ Set.uIoc 0 Real.pi → θ ∈ Set.Ioo 0 Real.pi := by
    intro θ h1 h2
    rw [Set.uIoc_of_le hpi.le] at h2
    exact ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩
  -- `φ`-part of the integral (`eq:PhiQuadratureExact`): `∫_0^{2π} e^{ipφ} dφ = 2π δ_{p0}`.
  have hphiInt : ∀ θ ∈ Set.Ioo 0 Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ) =
      (if p = 0 then (2 * Real.pi : ℂ) else 0) * A θ := by
    intro θ hθ
    rw [integral_congr fun φ _ => hform θ hθ φ, intervalIntegral.integral_mul_const, integral_exp_azimuth]
  -- `φ`-part of the sum (`eq:PhiQuadratureExact`, `lem:AzimuthExactness`).
  have hphiSum : (2 * Real.pi / (2 * L + 1 : ℕ) : ℂ) *
      ∑ k : Fin (2 * L + 1), exp (I * p * azimuth (2 * L + 1) k) =
        if p = 0 then (2 * Real.pi : ℂ) else 0 := by
    obtain ⟨h1, h2⟩ := azimuthExactness_sampling L p hp
    rw [← h2, ← h1, Fin.sum_univ_eq_sum_range (fun k => exp (I * p * azimuth (2 * L + 1) k))]
  -- The quadrature sum factorizes (`eq:QuadSplitSum`).
  have hsum : quadSum node weight f =
      (if p = 0 then (2 * Real.pi : ℂ) else 0) * ∑ i, (weight i : ℂ) * A (polarAngle node i) := by
    rw [← hphiSum, mul_sum, quadSum, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [samplePt, hform _ (polarAngle_mem node hmem i), samplingWeight]
    push_cast
    ring
  -- Integrability in the azimuth: for `θ ∈ (0, π)` the integrand is continuous, and at the
  -- poles it is constant.
  have hinner : ∀ θ ∈ Set.Icc 0 Real.pi,
      IntervalIntegrable (fun φ => f (spherePt θ φ)) volume 0 (2 * Real.pi) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with h0 | h0
    · subst h0
      simp only [(spherePt_pole _).1]
      exact intervalIntegrable_const
    rcases eq_or_lt_of_le hθ.2 with hπ | hπ
    · subst hπ
      simp only [(spherePt_pole _).2]
      exact intervalIntegrable_const
    refine (Continuous.intervalIntegrable (by fun_prop :
      Continuous fun φ : ℝ => exp (I * p * φ) * A θ) _ _).congr fun φ _ => ?_
    exact (hform θ ⟨h0, hπ⟩ φ).symm
  by_cases hp0 : p = 0
  · -- `m = m'`: the `θ`-parts agree by the Gauss–Legendre exactness (`eq:ThetaQuadratureExact`).
    obtain ⟨κ, u, hu, hA⟩ := hpoly hp0
    have hae : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc 0 Real.pi →
        (∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ)) * Real.sin θ =
          (2 * Real.pi * κ) * ((u.eval (Real.cos θ) * Real.sin θ : ℝ) : ℂ) := by
      refine hne.mono fun θ h1 h2 => ?_
      have hθ := hIoo θ h1 h2
      rw [hphiInt θ hθ, hA θ hθ]
      simp only [hp0, ↓reduceIte]
      push_cast
      ring
    have hcont : Continuous fun θ : ℝ =>
        (2 * Real.pi * κ) * ((u.eval (Real.cos θ) * Real.sin θ : ℝ) : ℂ) := by
      have : Continuous fun θ : ℝ => u.eval (Real.cos θ) * Real.sin θ :=
        (u.continuous.comp Real.continuous_cos).mul Real.continuous_sin
      fun_prop
    refine ⟨hinner, intervalIntegrable_of_ae (hcont.intervalIntegrable _ _) hae, ?_⟩
    rw [sphereIntegral, integral_congr_ae hae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, integral_poly_cos, hexact u hu, hsum]
    simp only [hp0, ↓reduceIte]
    rw [Complex.ofReal_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hA _ (polarAngle_mem node hmem i), cos_polarAngle node hmem i]
    push_cast
    ring
  · -- `m ≠ m'`: both `φ`-parts vanish.
    have hae : ∀ᵐ θ ∂(volume : Measure ℝ), θ ∈ Set.uIoc 0 Real.pi →
        (∫ φ in (0 : ℝ)..2 * Real.pi, f (spherePt θ φ)) * Real.sin θ = (fun _ => 0) θ := by
      refine hne.mono fun θ h1 h2 => ?_
      rw [hphiInt θ (hIoo θ h1 h2)]
      simp [hp0]
    refine ⟨hinner, intervalIntegrable_of_ae intervalIntegrable_const hae, ?_⟩
    rw [sphereIntegral, integral_congr_ae hae, hsum]
    simp [hp0]

end Exact

/-! ### The four products of vector spherical harmonics -/

/-- `(e^{imφ})^* e^{im'φ} = e^{i(m'-m)φ}`. -/
theorem conj_exp_mul_exp (m m' : ℤ) (φ : ℝ) :
    star (exp (I * m * φ)) * exp (I * m' * φ) = exp (I * ((m' - m : ℤ) : ℂ) * φ) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  push_cast
  ring

section Products

variable (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ)

/-- `θ`-part of `a_{ℓm}^* a_{ℓ'm'}`: `N_{ℓm} N_{ℓ'm'} ∂_θP_ℓ^m(cos θ) ∂_θP_{ℓ'}^{m'}(cos θ)`. -/
noncomputable def thetaAA (ℓ ℓ' : ℕ) (m m' : ℤ) (θ : ℝ) : ℂ :=
  N ℓ m * N ℓ' m' * ((deriv (fun x => P ℓ m (Real.cos x)) θ : ℝ) *
    (deriv (fun x => P ℓ' m' (Real.cos x)) θ : ℝ))

/-- `θ`-part of `b_{ℓm}^* b_{ℓ'm'}`: `N_{ℓm} N_{ℓ'm'} (mm'/sin²θ) P_ℓ^m(cos θ) P_{ℓ'}^{m'}(cos θ)`. -/
noncomputable def thetaBB (ℓ ℓ' : ℕ) (m m' : ℤ) (θ : ℝ) : ℂ :=
  N ℓ m * N ℓ' m' * (m * m' / (Real.sin θ : ℂ) ^ 2 * P ℓ m (Real.cos θ) * P ℓ' m' (Real.cos θ))

/-- `θ`-part of `a_{ℓm}^* b_{ℓ'm'}`: `N_{ℓm} N_{ℓ'm'} (i/sin θ) m' ∂_θP_ℓ^m(cos θ) P_{ℓ'}^{m'}(cos θ)`. -/
noncomputable def thetaAB (ℓ ℓ' : ℕ) (m m' : ℤ) (θ : ℝ) : ℂ :=
  N ℓ m * N ℓ' m' * (I / Real.sin θ * (m' * (deriv (fun x => P ℓ m (Real.cos x)) θ : ℝ) *
    P ℓ' m' (Real.cos θ)))

/-- `θ`-part of `b_{ℓm}^* a_{ℓ'm'}`: `-N_{ℓm} N_{ℓ'm'} (i/sin θ) m P_ℓ^m(cos θ) ∂_θP_{ℓ'}^{m'}(cos θ)`. -/
noncomputable def thetaBA (ℓ ℓ' : ℕ) (m m' : ℤ) (θ : ℝ) : ℂ :=
  N ℓ m * N ℓ' m' * (-(I / Real.sin θ) * (m * P ℓ m (Real.cos θ) *
    (deriv (fun x => P ℓ' m' (Real.cos x)) θ : ℝ)))

/-- The four products of the components `a, b` of `lem:vsh_components`, each with the
factor `e^{i(m'-m)φ}` split off (`eq:QuadPsiPsi`, `eq:QuadPhiPsi`; `N_{ℓm}` and `P_ℓ^m(cos θ)` are
real). -/
theorem comp_products (ℓ ℓ' : ℕ) (m m' : ℤ) (θ φ : ℝ) :
    star (compA P N ℓ m θ φ) * compA P N ℓ' m' θ φ =
      exp (I * ((m' - m : ℤ) : ℂ) * φ) * thetaAA P N ℓ ℓ' m m' θ ∧
    star (compB P N ℓ m θ φ) * compB P N ℓ' m' θ φ =
      exp (I * ((m' - m : ℤ) : ℂ) * φ) * thetaBB P N ℓ ℓ' m m' θ ∧
    star (compA P N ℓ m θ φ) * compB P N ℓ' m' θ φ =
      exp (I * ((m' - m : ℤ) : ℂ) * φ) * thetaAB P N ℓ ℓ' m m' θ ∧
    star (compB P N ℓ m θ φ) * compA P N ℓ' m' θ φ =
      exp (I * ((m' - m : ℤ) : ℂ) * φ) * thetaBA P N ℓ ℓ' m m' θ := by
  rw [← conj_exp_mul_exp m m' φ]
  simp only [compA, compB, thetaAA, thetaBB, thetaAB, thetaBA, star_mul', Complex.star_def,
    Complex.conj_ofReal, map_div₀, map_mul, Complex.conj_I, map_intCast]
  refine ⟨by ring, ?_, by ring, by ring⟩
  linear_combination (-(N ℓ m * N ℓ' m' * (starRingEnd ℂ (exp (I * m * φ))) *
    exp (I * m' * φ) * m * m' / (Real.sin θ : ℂ) ^ 2 * P ℓ m (Real.cos θ) *
      P ℓ' m' (Real.cos θ) : ℂ)) * Complex.I_sq

end Products

/-! ### Hypotheses on the associated Legendre functions and the vector spherical harmonics -/

/-- `def:legendre`: `P_ℓ^m` is differentiable on `(-1, 1)`. -/
def LegendreDifferentiable (P : ℕ → ℤ → ℝ → ℝ) : Prop :=
  ∀ (ℓ : ℕ) (m : ℤ), ∀ t ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (P ℓ m) t

/-- `lem:ThetaDegrees` (`eq:ThetaTerms`, `eq:ThetaDegreeBounds`): the first term, the second term
and the cross term coincide on `(-1, 1)` with polynomials of degree at most `ℓ+ℓ'`, `ℓ+ℓ'-2`,
`ℓ+ℓ'-1`. -/
def ThetaDegrees (P : ℕ → ℤ → ℝ → ℝ) : Prop :=
  ∀ (ℓ ℓ' : ℕ) (m : ℤ), |m| ≤ ℓ → |m| ≤ ℓ' →
    (∃ u : Polynomial ℝ, u.natDegree ≤ ℓ + ℓ' ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (1 - t ^ 2) * deriv (P ℓ m) t * deriv (P ℓ' m) t = u.eval t) ∧
    (∃ u : Polynomial ℝ, u.natDegree ≤ ℓ + ℓ' - 2 ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (m : ℝ) ^ 2 / (1 - t ^ 2) * P ℓ m t * P ℓ' m t = u.eval t) ∧
    (∃ u : Polynomial ℝ, u.natDegree ≤ ℓ + ℓ' - 1 ∧ ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (m : ℝ) * deriv (fun x => P ℓ m x * P ℓ' m x) t = u.eval t)

/-- `lem:vsh_components` (first line of `eq:vsh_components`, `eq:QuadPsiComponents`): at the
point with polar angle `θ ∈ (0, π)` and azimuth `φ`, `Ψ_{ℓm} = a_{ℓm} θ̂ + b_{ℓm} φ̂`. -/
def PsiComponents (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ)
    (Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ m : ℤ, |m| ≤ ℓ → ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ,
    Ψ ℓ m (spherePt θ φ) =
      WithLp.toLp 2 (compA P N ℓ m θ φ • thetaHat θ φ + compB P N ℓ m θ φ • phiHat θ φ)

/-- `def:vsh` (`eq:vsh`): `Φ_{ℓm}(r̂) = r̂ × Ψ_{ℓm}(r̂)`. -/
def PhiCross (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ m : ℤ, |m| ≤ ℓ → ∀ r : UnitSphere,
    Φ ℓ m r = WithLp.toLp 2
      (crossProduct (fun i => ((r : EuclideanSpace ℝ (Fin 3)) i : ℂ)) (Ψ ℓ m r).ofLp)

/-- The components of `Φ_{ℓm}`: `Φ_{ℓm} = -b_{ℓm} θ̂ + a_{ℓm} φ̂` (`lem:vsh_components`). -/
theorem phi_components (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ)
    (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (hΨ : PsiComponents P N Ψ) (hΦ : PhiCross Φ Ψ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℤ) (hm : |m| ≤ ℓ)
    (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    Φ ℓ m (spherePt θ φ) = WithLp.toLp 2
      ((-compB P N ℓ m θ φ) • thetaHat θ φ + compA P N ℓ m θ φ • phiHat θ φ) := by
  rw [hΦ ℓ hℓ m hm, hΨ ℓ hℓ m hm θ hθ φ, rHat_spherePt, WithLp.ofLp_toLp, map_add, map_smul,
    map_smul, (cross_rHat θ φ).1, (cross_rHat θ φ).2, smul_neg, neg_smul, add_comm]

/-- The chain rule `∂_θ f(cos θ) = -sin θ f'(cos θ)` (`eq:ThetaSubstitution`). -/
theorem deriv_comp_cos (f : ℝ → ℝ) (θ : ℝ) (hf : DifferentiableAt ℝ f (Real.cos θ)) :
    deriv (fun x => f (Real.cos x)) θ = -Real.sin θ * deriv f (Real.cos θ) := by
  have h := hf.hasDerivAt.comp θ (Real.hasDerivAt_cos θ)
  rw [show (fun x => f (Real.cos x)) = f ∘ Real.cos from rfl, h.deriv]
  ring

/-- **Exactness for the four products** (`eq:QuadFourProducts`). -/
theorem vsh_quadExact {L : ℕ} (node weight : Fin (L + 1) → ℝ)
    (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1)
    (hexact : ∀ u : Polynomial ℝ, u.natDegree ≤ 2 * (L + 1) - 1 →
      ∫ t in (-1 : ℝ)..1, u.eval t = ∑ j, weight j * u.eval (node j))
    (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (hdiff : LegendreDifferentiable P) (hdeg : ThetaDegrees P) (hΨ : PsiComponents P N Ψ)
    (hΦ : PhiCross Φ Ψ) (ℓ ℓ' : ℕ) (m m' : ℤ) (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hℓ' : 1 ≤ ℓ')
    (hℓ'L : ℓ' ≤ L) (hm : |m| ≤ ℓ) (hm' : |m'| ≤ ℓ') :
    QuadExact node weight (fun r => herm (Φ ℓ m r) (Φ ℓ' m' r)) ∧
    QuadExact node weight (fun r => herm (Ψ ℓ m r) (Ψ ℓ' m' r)) ∧
    QuadExact node weight (fun r => herm (Φ ℓ m r) (Ψ ℓ' m' r)) ∧
    QuadExact node weight (fun r => herm (Ψ ℓ m r) (Φ ℓ' m' r)) := by
  -- Range of the frequency `p = m' - m` (`eq:FrequencyRange`).
  have hp : |m' - m| ≤ 2 * (L : ℤ) := by
    obtain ⟨h1, h2⟩ := abs_le.mp hm
    obtain ⟨h3, h4⟩ := abs_le.mp hm'
    have h5 : (ℓ : ℤ) ≤ L := by exact_mod_cast hℓL
    have h6 : (ℓ' : ℤ) ≤ L := by exact_mod_cast hℓ'L
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- The products in the components (`eq:QuadProductsRelations`, `eq:QuadPsiPsi`,
  -- `eq:QuadPhiPsi`): each is `e^{ipφ} A(θ)` (`eq:QuadProductForm`).
  have hform : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ,
      herm (Φ ℓ m (spherePt θ φ)) (Φ ℓ' m' (spherePt θ φ)) =
        exp (I * ((m' - m : ℤ) : ℂ) * φ) *
          (thetaBB P N ℓ ℓ' m m' θ + thetaAA P N ℓ ℓ' m m' θ) ∧
      herm (Ψ ℓ m (spherePt θ φ)) (Ψ ℓ' m' (spherePt θ φ)) =
        exp (I * ((m' - m : ℤ) : ℂ) * φ) *
          (thetaAA P N ℓ ℓ' m m' θ + thetaBB P N ℓ ℓ' m m' θ) ∧
      herm (Φ ℓ m (spherePt θ φ)) (Ψ ℓ' m' (spherePt θ φ)) =
        exp (I * ((m' - m : ℤ) : ℂ) * φ) *
          (-thetaBA P N ℓ ℓ' m m' θ + thetaAB P N ℓ ℓ' m m' θ) ∧
      herm (Ψ ℓ m (spherePt θ φ)) (Φ ℓ' m' (spherePt θ φ)) =
        exp (I * ((m' - m : ℤ) : ℂ) * φ) *
          (-thetaAB P N ℓ ℓ' m m' θ + thetaBA P N ℓ ℓ' m m' θ) := by
    intro θ hθ φ
    obtain ⟨haa, hbb, hab, hba⟩ := comp_products P N ℓ ℓ' m m' θ φ
    rw [phi_components P N Φ Ψ hΨ hΦ ℓ hℓ m hm θ hθ φ,
      phi_components P N Φ Ψ hΨ hΦ ℓ' hℓ' m' hm' θ hθ φ, hΨ ℓ hℓ m hm θ hθ φ,
      hΨ ℓ' hℓ' m' hm' θ hθ φ, herm_frame, herm_frame, herm_frame, herm_frame, star_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination hbb + haa
    · linear_combination haa + hbb
    · linear_combination -hba + hab
    · linear_combination -hab + hba
  -- `θ`-part for `m = m'` (`eq:ThetaFactorsPolynomial`, `eq:ThetaFactorDegree`): the
  -- `θ`-parts are polynomials of degree at most `ℓ+ℓ' ≤ 2L` in `t = cos θ`.
  have htheta : m' - m = 0 → ∃ (u v : Polynomial ℝ), u.natDegree ≤ 2 * (L + 1) - 1 ∧
      v.natDegree ≤ 2 * (L + 1) - 1 ∧ ∀ θ ∈ Set.Ioo 0 Real.pi,
        thetaAA P N ℓ ℓ' m m' θ + thetaBB P N ℓ ℓ' m m' θ =
          (N ℓ m * N ℓ' m' : ℂ) * u.eval (Real.cos θ) ∧
        thetaAB P N ℓ ℓ' m m' θ - thetaBA P N ℓ ℓ' m m' θ =
          (-I * (N ℓ m * N ℓ' m')) * v.eval (Real.cos θ) := by
    intro hmm
    obtain rfl : m' = m := by omega
    have hm'' : |m'| ≤ ℓ' := hm'
    obtain ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩⟩ := hdeg ℓ ℓ' m' hm hm''
    refine ⟨u₁ + u₂, u₃, (Polynomial.natDegree_add_le u₁ u₂).trans (max_le (by omega)
      (by omega)), by omega, fun θ hθ => ?_⟩
    -- `t = cos θ ∈ (-1, 1)` and `sin θ ≠ 0` for `θ ∈ (0, π)`.
    have ht : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
        rwa [Real.cos_pi] at this
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
        rwa [Real.cos_zero] at this
    have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
    -- `∂_θ = -sin θ d/dt` (`eq:ThetaSubstitution`).
    have hD := deriv_comp_cos (P ℓ m') θ (hdiff ℓ m' _ ht)
    have hD' := deriv_comp_cos (P ℓ' m') θ (hdiff ℓ' m' _ ht)
    -- First and second term (`eq:ThetaFactorsPolynomial`, first line).
    have hreal₁ : deriv (fun x => P ℓ m' (Real.cos x)) θ * deriv (fun x => P ℓ' m' (Real.cos x)) θ
        + (m' : ℝ) * m' / Real.sin θ ^ 2 * P ℓ m' (Real.cos θ) * P ℓ' m' (Real.cos θ) =
          (u₁ + u₂).eval (Real.cos θ) := by
      rw [Polynomial.eval_add, ← h₁ _ ht, ← h₂ _ ht, hD, hD', ← Real.sin_sq θ]
      ring
    -- Cross term (`eq:ThetaFactorsPolynomial`, second line), with the product rule.
    have hreal₃ : (m' : ℝ) * (deriv (P ℓ m') (Real.cos θ) * P ℓ' m' (Real.cos θ) +
        P ℓ m' (Real.cos θ) * deriv (P ℓ' m') (Real.cos θ)) = u₃.eval (Real.cos θ) := by
      have hmul := (hdiff ℓ m' _ ht).hasDerivAt.mul (hdiff ℓ' m' _ ht).hasDerivAt
      rw [← h₃ _ ht, show (fun x => P ℓ m' x * P ℓ' m' x) = P ℓ m' * P ℓ' m' from rfl, hmul.deriv]
    constructor
    · rw [← hreal₁]
      simp only [thetaAA, thetaBB, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_intCast]
      ring
    · rw [← hreal₃]
      simp only [thetaAB, thetaBA, hD, hD', Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_intCast]
      field_simp
      ring
  obtain ⟨hΦΦ, hΨΨ, hΦΨ, hΨΦ⟩ := (⟨fun θ hθ φ => (hform θ hθ φ).1,
    fun θ hθ φ => (hform θ hθ φ).2.1, fun θ hθ φ => (hform θ hθ φ).2.2.1,
    fun θ hθ φ => (hform θ hθ φ).2.2.2⟩ : _ ∧ _ ∧ _ ∧ _)
  refine ⟨quadExact_of_form node weight hmem hexact _ (m' - m) _ hp hΦΦ fun hp0 => ?_,
    quadExact_of_form node weight hmem hexact _ (m' - m) _ hp hΨΨ fun hp0 => ?_,
    quadExact_of_form node weight hmem hexact _ (m' - m) _ hp hΦΨ fun hp0 => ?_,
    quadExact_of_form node weight hmem hexact _ (m' - m) _ hp hΨΦ fun hp0 => ?_⟩ <;>
    obtain ⟨u, v, hu, hv, huv⟩ := htheta hp0
  · exact ⟨_, u, hu, fun θ hθ => by rw [add_comm, (huv θ hθ).1]⟩
  · exact ⟨_, u, hu, fun θ hθ => (huv θ hθ).1⟩
  · exact ⟨_, v, hv, fun θ hθ => by rw [neg_add_eq_sub, (huv θ hθ).2]⟩
  · refine ⟨I * (N ℓ m * N ℓ' m'), v, hv, fun θ hθ => ?_⟩
    linear_combination -(huv θ hθ).2

/-- `Φ̂_{ℓm}^H Ψ̂_{ℓ'm'}` and the like: the normalization constants are real. -/
theorem herm_normalized (X Y : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) (ℓ ℓ' : ℕ)
    (m m' : ℤ) (r : UnitSphere) :
    herm (normalized X ℓ m r) (normalized Y ℓ' m' r) =
      (((1 / Real.sqrt (ℓ * (ℓ + 1)) : ℝ) : ℂ) * ((1 / Real.sqrt (ℓ' * (ℓ' + 1)) : ℝ) : ℂ)) *
        herm (X ℓ m r) (Y ℓ' m' r) := by
  simp only [normalized, herm_eq_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

/-- Each product of two spanning functions `Φ̂_{ℓm}`, `Ψ̂_{ℓm}` of `V_L` is integrated exactly. -/
theorem pair_quadExact {L : ℕ} (node weight : Fin (L + 1) → ℝ)
    (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (hvsh : ∀ (ℓ ℓ' : ℕ) (m m' : ℤ), 1 ≤ ℓ → ℓ ≤ L → 1 ≤ ℓ' → ℓ' ≤ L → |m| ≤ ℓ → |m'| ≤ ℓ' →
      QuadExact node weight (fun r => herm (Φ ℓ m r) (Φ ℓ' m' r)) ∧
      QuadExact node weight (fun r => herm (Ψ ℓ m r) (Ψ ℓ' m' r)) ∧
      QuadExact node weight (fun r => herm (Φ ℓ m r) (Ψ ℓ' m' r)) ∧
      QuadExact node weight (fun r => herm (Ψ ℓ m r) (Φ ℓ' m' r)))
    (x y : vshIndex L) :
    QuadExact node weight fun r =>
      herm (vshBasisFamily L (normalized Φ) (normalized Ψ) y r)
        (vshBasisFamily L (normalized Φ) (normalized Ψ) x r) := by
  obtain ⟨⟨b', ⟨ℓ', m'⟩⟩, hx⟩ := x
  obtain ⟨⟨b, ⟨ℓ, m⟩⟩, hy⟩ := y
  have hx' : (1 ≤ ℓ' ∧ ℓ' ≤ L) ∧ |m'| ≤ ℓ' := by
    simpa [vshIndex, mem_degreePairs] using hx
  have hy' : (1 ≤ ℓ ∧ ℓ ≤ L) ∧ |m| ≤ ℓ := by
    simpa [vshIndex, mem_degreePairs] using hy
  obtain ⟨h1, h2, h3, h4⟩ := hvsh ℓ ℓ' m m' hy'.1.1 hy'.1.2 hx'.1.1 hx'.1.2 hy'.2 hx'.2
  -- The normalization constants are real factors.
  have key : ∀ X Y : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3),
      QuadExact node weight (fun r => herm (X ℓ m r) (Y ℓ' m' r)) →
      QuadExact node weight (fun r => herm (normalized X ℓ m r) (normalized Y ℓ' m' r)) := by
    intro X Y h
    simp only [herm_normalized]
    exact h.const_mul node weight _
  cases b <;> cases b'
  · exact key Ψ Ψ h2
  · exact key Ψ Φ h4
  · exact key Φ Ψ h3
  · exact key Φ Φ h1

/-- `G^H F` for `F = ∑_x f_x e_x`, `G = ∑_y g_y e_y` is `∑_x ∑_y g_y^* f_x e_y^H e_x`. -/
theorem herm_expand {ι : Type*} [Fintype ι] (e : ι → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (f g : ι → ℂ) (r : UnitSphere) :
    herm ((∑ y, g y • e y) r) ((∑ x, f x • e x) r) =
      ∑ x, ∑ y, (starRingEnd ℂ (g y) * f x) * herm (e y r) (e x r) := by
  simp only [herm_eq_inner, Finset.sum_apply, Pi.smul_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  ring

end QuadratureInnerProduct

open QuadratureInnerProduct SphereSampling

/-- **Lemma (Exact Quadrature)**, `lem:SphereQuadrature`.

For all `F, G ∈ V_L`, `∑_q w_q G(p̂_q)^H F(p̂_q) = ∫_{S²} G^H F dΩ = ⟨F, G⟩_𝓕`
(`eq:SphereQuadrature`), and each of the four integrals of products of
the vector spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ, ℓ' ≤ L`, `|m| ≤ ℓ`, `|m'| ≤ ℓ'`
equals the weighted sum of its integrand. -/
theorem sphereQuadrature (L : ℕ) (node weight : Fin (L + 1) → ℝ)
    -- `eq:GaussLegendreNodes` (`lem:GaussLegendreExactness`)
    (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1)
    -- `lem:GaussLegendreExactness` with `n = L+1` (`eq:GaussLegendreExactness`)
    (hexact : ∀ u : Polynomial ℝ, u.natDegree ≤ 2 * (L + 1) - 1 →
      ∫ t in (-1 : ℝ)..1, u.eval t = ∑ j, weight j * u.eval (node j))
    (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    -- `def:legendre`
    (hdiff : LegendreDifferentiable P)
    -- `lem:ThetaDegrees`
    (hdeg : ThetaDegrees P)
    -- `lem:vsh_components`
    (hΨ : PsiComponents P N Ψ)
    -- `def:vsh`
    (hΦ : PhiCross Φ Ψ) :
    (∀ F ∈ bandLimited L (normalized Φ) (normalized Ψ),
      ∀ G ∈ bandLimited L (normalized Φ) (normalized Ψ),
        quadSum node weight (fun r => herm (G r) (F r)) =
            sphereIntegral (fun r => herm (G r) (F r)) ∧
          sphereIntegral (fun r => herm (G r) (F r)) = farFieldInner F G) ∧
    (∀ (ℓ ℓ' : ℕ) (m m' : ℤ), 1 ≤ ℓ → ℓ ≤ L → 1 ≤ ℓ' → ℓ' ≤ L → |m| ≤ ℓ → |m'| ≤ ℓ' →
      sphereIntegral (fun r => herm (Φ ℓ m r) (Φ ℓ' m' r)) =
          quadSum node weight (fun r => herm (Φ ℓ m r) (Φ ℓ' m' r)) ∧
        sphereIntegral (fun r => herm (Ψ ℓ m r) (Ψ ℓ' m' r)) =
          quadSum node weight (fun r => herm (Ψ ℓ m r) (Ψ ℓ' m' r)) ∧
        sphereIntegral (fun r => herm (Φ ℓ m r) (Ψ ℓ' m' r)) =
          quadSum node weight (fun r => herm (Φ ℓ m r) (Ψ ℓ' m' r)) ∧
        sphereIntegral (fun r => herm (Ψ ℓ m r) (Φ ℓ' m' r)) =
          quadSum node weight (fun r => herm (Ψ ℓ m r) (Φ ℓ' m' r))) := by
  have hvsh := vsh_quadExact node weight hmem hexact P N Φ Ψ hdiff hdeg hΨ hΦ
  refine ⟨?_, fun ℓ ℓ' m m' hℓ hℓL hℓ' hℓ'L hm hm' => ?_⟩
  swap
  · -- The four products (`eq:QuadFourProducts`).
    obtain ⟨h1, h2, h3, h4⟩ := hvsh ℓ ℓ' m m' hℓ hℓL hℓ' hℓ'L hm hm'
    exact ⟨h1.exact, h2.exact, h3.exact, h4.exact⟩
  -- All `F, G ∈ V_L` (`eq:QuadBandLimitedExpansion`, `eq:QuadBandLimitedExact`).
  intro F hF G hG
  refine ⟨?_, ?_⟩
  · -- Expansion of `F` and `G` in the spanning functions and of `G^H F` in their products.
    rw [bandLimited, Submodule.mem_span_range_iff_exists_fun] at hF hG
    obtain ⟨f, rfl⟩ := hF
    obtain ⟨g, rfl⟩ := hG
    have hQ : QuadExact node weight fun r => herm
        ((∑ y, g y • vshBasisFamily L (normalized Φ) (normalized Ψ) y) r)
        ((∑ x, f x • vshBasisFamily L (normalized Φ) (normalized Ψ) x) r) := by
      simp only [herm_expand]
      exact QuadExact.sum node weight _ _ fun x _ => QuadExact.sum node weight _ _ fun y _ =>
        (pair_quadExact node weight Φ Ψ hvsh x y).const_mul node weight _
    exact hQ.exact.symm
  · -- Second equality: `F · G^* = G^H F` (`eq:ip_far_fields`).
    simp only [farFieldInner, herm]
    congr 1
    funext r
    exact sum_congr rfl fun j _ => mul_comm _ _

/-- **Corollary (Discrete Inner Product)**, `cor:DiscreteInnerProduct`
(`eq:DiscreteInnerProduct`): for all `X, Y ∈ V_L`, `⟨X, Y⟩_𝓕 = ∑_q w_q Y(p̂_q)^H X(p̂_q)`.
Proved as in the alternative argument of the thesis, from `lem:SphereQuadrature` with
`F = X` and `G = Y`. -/
theorem discreteInnerProduct (L : ℕ) (node weight : Fin (L + 1) → ℝ)
    -- `eq:GaussLegendreNodes` (`lem:GaussLegendreExactness`)
    (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1)
    -- `lem:GaussLegendreExactness` with `n = L+1` (`eq:GaussLegendreExactness`)
    (hexact : ∀ u : Polynomial ℝ, u.natDegree ≤ 2 * (L + 1) - 1 →
      ∫ t in (-1 : ℝ)..1, u.eval t = ∑ j, weight j * u.eval (node j))
    (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    -- `def:legendre`
    (hdiff : LegendreDifferentiable P)
    -- `lem:ThetaDegrees`
    (hdeg : ThetaDegrees P)
    -- `lem:vsh_components`
    (hΨ : PsiComponents P N Ψ)
    -- `def:vsh`
    (hΦ : PhiCross Φ Ψ) :
    ∀ X ∈ bandLimited L (normalized Φ) (normalized Ψ),
      ∀ Y ∈ bandLimited L (normalized Φ) (normalized Ψ),
        farFieldInner X Y = quadSum node weight (fun r => herm (Y r) (X r)) := by
  intro X hX Y hY
  obtain ⟨h1, h2⟩ :=
    (sphereQuadrature L node weight hmem hexact P N Φ Ψ hdiff hdeg hΨ hΦ).1 X hX Y hY
  rw [← h2, h1]

end Thesis
