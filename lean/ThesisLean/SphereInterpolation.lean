/-
Theorem (Interpolation Formula), proofs/22_SphereInterpolation.tex,
label `thm:SphereInterpolation`.

Let `L ∈ ℕ`, and let `p̂_q` and `w_q` with `q ∈ {1, …, Q}` be the sampling points and weights
of Definition (Sampling Points and Weights), `def:SpherePoints`.  Then, for every `F ∈ V_L` and
every `r̂ ∈ S²`,
  `F(r̂) = ∑_{q=1}^{Q} w_q K_L(r̂, p̂_q) F(p̂_q)
         = ∑_{i=1}^{L+1} ∑_{k=0}^{2L} w_{ik} K_L(r̂, p̂_{ik}) F(p̂_{ik})`.  (`eq:SphereInterpolation`)

Lemma (Range of the Interpolation Operator), proofs/22_SphereInterpolation.tex,
label `lem:InterpolationProjection`.

Let `L ∈ ℕ`, and let `I_L` be the interpolation operator (`def:InterpolationOperator`),
  `(I_L G)(r̂) = ∑_{q=1}^{Q} w_q K_L(r̂, p̂_q) G(p̂_q)`                    (`eq:InterpolationOperator`)
for continuous tangential fields `G`, i.e. continuous `G : S² → ℂ³` with `r̂ · G(r̂) = 0` for
every `r̂ ∈ S²` (`eq:ContinuousTangentialField`).  Then `I_L` is linear, every element of `V_L`
is a continuous tangential field on `S²`, and every continuous tangential field `G` on `S²`
satisfies
  `I_L G ∈ V_L`,   `I_L F = F` for `F ∈ V_L`.                         (`eq:InterpolationProjection`)

Modelling (as in `ThesisLean.QuadratureInnerProduct` and `ThesisLean.SphereSampling`).
* The Gauss–Legendre nodes and weights of order `L+1` are arbitrary functions
  `node weight : Fin (L+1) → ℝ`; the single index `q` (`eq:SpherePointsSingleIndex`) is the pair
  `(i, k) ∈ Fin (L+1) × Fin (2L+1)`, the sampling point `p̂_{ik}` is `samplePt node i k ∈ S²`
  and the weight `w_{ik}` is `samplingWeight weight i k`.
* `S²` is `UnitSphere`, the integral over `S²` is `sphereIntegral` (`dΩ = sin θ dθ dφ`), and
  `u^H v = ∑_j u_j^* v_j` is `herm u v` for `u, v ∈ ℂ³ = EuclideanSpace ℂ (Fin 3)`.
* The vector spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}` are arbitrary functions
  `Φ Ψ : ℕ → ℤ → S² → ℂ³` subject to the hypotheses of `lem:SphereQuadrature` below; the
  normalized ones are `normalized Φ`, `normalized Ψ` (`eq:vsh_normalized`), and
  `V_L = bandLimited L (normalized Φ) (normalized Ψ)` (`eq:BandLimited`), the span of the
  normalized functions with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ`; its elements are functions `S² → ℂ³`.
* The vector sinc kernel `K_L` is `sincKernel L (normalized Φ) (normalized Ψ)` of
  `ThesisLean.SphereSampling` (first line of `eq:SincKernel`), a `3 × 3` complex matrix, and
  `K_L(r̂, ŝ) v` is `Matrix.mulVec`.  The integral of the vector `K_L(r̂, ŝ) F(ŝ)` over `S²` is
  taken componentwise.
* `r̂ · G(r̂) = ∑_j r̂_j G_j(r̂)` with the real coordinates `r̂_j` of `r̂` (`IsContTangential`).
  The interpolation operator is `interpolant`, defined by `eq:InterpolationOperator` for every
  function `G : S² → ℂ³`; the lemma states its properties for continuous tangential fields.
  "`I_L` is linear" is stated as: linear combinations of continuous tangential fields are
  continuous tangential fields, and `I_L (aG + bH) = a I_L G + b I_L H`.

Assumptions (results of other thesis statements that are not formalized in Lean).
* The hypotheses of `Thesis.sphereQuadrature` (`lem:SphereQuadrature`), which the proof of
  `thm:SphereInterpolation` cites: `eq:GaussLegendreNodes` and `eq:GaussLegendreExactness`
  (`lem:GaussLegendreExactness`, `n = L+1`), `def:legendre` (`LegendreDifferentiable`),
  `lem:ThetaDegrees` (`ThetaDegrees`), `lem:vsh_components` (`PsiComponents`) and `def:vsh`
  (`PhiCross`); see `ThesisLean.QuadratureInnerProduct`.
* `lem:SincKernelReproducing` (`eq:SincKernelReproducing`), the reproducing property: for every
  `F ∈ V_L`, every `r̂ ∈ S²` and every component `j ∈ {1, 2, 3}`,
    `F_j(r̂) = ∫_{S²} (K_L(r̂, ŝ) F(ŝ))_j dΩ(ŝ)`.
* `def:vsh` (continuity, cited in the proof of `lem:InterpolationProjection`): `Φ_{ℓm}` and
  `Ψ_{ℓm}` are continuous on `S²` for `1 ≤ ℓ` and `|m| ≤ ℓ`.

Everything else is proved: the rows of the kernel (`eq:InterpolationRowField`,
`eq:InterpolationRowProduct`), `G_j ∈ V_L`, the quadrature step (`eq:InterpolationComponent`)
via `Thesis.sphereQuadrature`, the enumeration `q = (i, k)` (second equality of
`eq:SphereInterpolation`); the linearity of `I_L`, the expansion `eq:InterpolantExpansion` and
`I_L G ∈ V_L`, the identity `eq:InterpolantIdentity`; and the tangentiality of the vector
spherical harmonics (`rem:VSHTangential`), which is not assumed: `Ψ_{ℓm}` is tangential at the
points with polar angle in `(0, π)` by `lem:vsh_components` (`r̂ ⊥ θ̂, φ̂`) and at the poles by
continuity, and `Φ_{ℓm} = r̂ × Ψ_{ℓm}` is tangential everywhere.
-/
import ThesisLean.QuadratureInnerProduct
import ThesisLean.VSHDiagonal

open Finset Filter Topology

namespace Thesis

namespace SphereInterpolation

open SphereSampling QuadratureInnerProduct

/-! ### Interpolation operator and continuous tangential fields (`def:InterpolationOperator`) -/

/-- A continuous tangential field on `S²` (`eq:ContinuousTangentialField`): `G` is continuous
and `r̂ · G(r̂) = 0` for every `r̂ ∈ S²`. -/
def IsContTangential (G : UnitSphere → EuclideanSpace ℂ (Fin 3)) : Prop :=
  Continuous G ∧ ∀ r : UnitSphere, ∑ j, (((r : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ) * G r j = 0

/-- The interpolant `(I_L G)(r̂) = ∑_q w_q K_L(r̂, p̂_q) G(p̂_q)` (`eq:InterpolationOperator`),
with the kernel `K_L` built from the (normalized) functions `Φ`, `Ψ`. -/
noncomputable def interpolant (L : ℕ) (node weight : Fin (L + 1) → ℝ)
    (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (G : UnitSphere → EuclideanSpace ℂ (Fin 3)) : UnitSphere → EuclideanSpace ℂ (Fin 3) :=
  fun r => WithLp.toLp 2 (∑ q : Fin (L + 1) × Fin (2 * L + 1),
    (samplingWeight weight q.1 q.2 : ℂ) •
      (sincKernel L Φ Ψ r (samplePt node q.1 q.2)).mulVec (G (samplePt node q.1 q.2)).ofLp)

/-! ### The kernel applied to a vector -/

/-- `(K_L(r̂, ŝ) v)_j = ∑_{ℓ,m} [(Φ_{ℓm}(ŝ)^H v) Φ_{ℓm}(r̂)_j + (Ψ_{ℓm}(ŝ)^H v) Ψ_{ℓm}(r̂)_j]`
(first line of `eq:SincKernel`). -/
theorem sincKernel_mulVec_apply (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (r s : UnitSphere) (v : EuclideanSpace ℂ (Fin 3)) (j : Fin 3) :
    (sincKernel L Φ Ψ r s).mulVec v.ofLp j =
      ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
        (herm (Φ ℓ m s) v * Φ ℓ m r j + herm (Ψ ℓ m s) v * Ψ ℓ m r j) := by
  rw [sincKernel, Matrix.sum_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  simp only [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply,
    op_smul_eq_mul, herm, dotProduct, Pi.star_apply]
  ring

/-- The spanning functions `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ` lie in their span
`bandLimited L Φ Ψ` (`eq:BandLimited`). -/
theorem mem_bandLimited (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (ℓ : ℕ) (hℓ : ℓ ∈ Icc 1 L) (m : ℤ) (hm : m ∈ Icc (-(ℓ : ℤ)) ℓ) :
    Φ ℓ m ∈ bandLimited L Φ Ψ ∧ Ψ ℓ m ∈ bandLimited L Φ Ψ := by
  have hx : ∀ b : Bool, (b, (⟨ℓ, m⟩ : Σ _ : ℕ, ℤ)) ∈ vshIndex L := by
    intro b
    simp only [vshIndex, mem_product, mem_univ, true_and, mem_degreePairs]
    exact ⟨mem_Icc.mp hℓ, abs_le.mpr (mem_Icc.mp hm)⟩
  exact ⟨Submodule.subset_span ⟨⟨_, hx true⟩, rfl⟩,
    Submodule.subset_span ⟨⟨_, hx false⟩, rfl⟩⟩

/-! ### Tangentiality of the vector spherical harmonics (`rem:VSHTangential`) -/

/-- A continuous function on `S²` that vanishes at every point with polar angle in `(0, π)`
vanishes on all of `S²`, the poles included. -/
theorem eq_zero_of_eq_zero_off_poles (f : UnitSphere → ℂ) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Ioo 0 Real.pi, ∀ φ : ℝ, f (spherePt θ φ) = 0) (r : UnitSphere) : f r = 0 := by
  obtain ⟨θ₀, hθ₀, φ₀, hr⟩ :=
    VSHDiagonal.exists_sphericalCoords (r : EuclideanSpace ℝ (Fin 3)) (by simp)
  have hr' : spherePt θ₀ φ₀ = r := Subtype.ext hr
  have hne : (𝓝[Set.Ioo 0 Real.pi] θ₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo Real.pi_pos.ne]; exact hθ₀)
  have hc : Continuous fun t => spherePt t φ₀ :=
    (VSHDiagonal.continuous_sphericalPoint φ₀).subtype_mk _
  have h1 : Tendsto (fun t => f (spherePt t φ₀)) (𝓝[Set.Ioo 0 Real.pi] θ₀) (𝓝 (f r)) := by
    rw [← hr']
    exact ((hf.comp hc).tendsto θ₀).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => f (spherePt t φ₀)) (𝓝[Set.Ioo 0 Real.pi] θ₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h t ht φ₀).symm)
  exact tendsto_nhds_unique h1 h2

/-- `r̂ · (α θ̂ + β φ̂) = 0` at the point with polar angle `θ` and azimuth `φ`. -/
theorem dot_rHat_frame (θ φ : ℝ) (α β : ℂ) :
    ∑ j, rHat θ φ j * (α • thetaHat θ φ + β • phiHat θ φ) j = 0 := by
  have hφ : ((Real.sin φ : ℂ)) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  simp [Fin.sum_univ_three, rHat, thetaHat, phiHat, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination (α * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) * hφ

/-- `rem:VSHTangential` for `Φ_{ℓm}` and `Ψ_{ℓm}`: from `lem:vsh_components`, `def:vsh` and the
continuity of `Ψ_{ℓm}`. -/
theorem vsh_tangential (P : ℕ → ℤ → ℝ → ℝ) (N : ℕ → ℤ → ℝ)
    (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (hΨ : PsiComponents P N Ψ) (hΦ : PhiCross Φ Ψ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (m : ℤ)
    (hm : |m| ≤ ℓ) (hcont : Continuous (Ψ ℓ m)) (r : UnitSphere) :
    ∑ j, (((r : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ) * Ψ ℓ m r j = 0 ∧
      ∑ j, (((r : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ) * Φ ℓ m r j = 0 := by
  refine ⟨?_, ?_⟩
  · -- `Ψ_{ℓm}`: in the basis `θ̂`, `φ̂` off the poles, by continuity at the poles.
    refine eq_zero_of_eq_zero_off_poles
      (fun r : UnitSphere => ∑ j, (((r : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ) * Ψ ℓ m r j)
      ?_ (fun θ hθ φ => ?_) r
    · refine continuous_finsetSum _ fun j _ => ?_
      refine (Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _ |>.comp
          continuous_subtype_val))).mul ?_
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hcont)
    · have h := dot_rHat_frame θ φ (compA P N ℓ m θ φ) (compB P N ℓ m θ φ)
      rw [← rHat_spherePt θ φ] at h
      simp only at h
      rw [hΨ ℓ hℓ m hm θ hθ φ]
      exact h
  · -- `Φ_{ℓm} = r̂ × Ψ_{ℓm}` is orthogonal to `r̂`.
    rw [hΦ ℓ hℓ m hm r]
    exact dot_self_cross _ _

/-! ### Continuous tangential fields form a subspace -/

/-- The subspace of continuous tangential fields on `S²`. -/
def contTangential : Submodule ℂ (UnitSphere → EuclideanSpace ℂ (Fin 3)) where
  carrier := {G | IsContTangential G}
  add_mem' := by
    rintro G H ⟨hG, hG'⟩ ⟨hH, hH'⟩
    refine ⟨hG.add hH, fun r => ?_⟩
    simp only [Pi.add_apply, PiLp.add_apply, mul_add, sum_add_distrib, hG' r, hH' r, add_zero]
  zero_mem' := ⟨continuous_const, fun r => by simp⟩
  smul_mem' := by
    rintro c G ⟨hG, hG'⟩
    refine ⟨hG.const_smul c, fun r => ?_⟩
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_zero c, ← hG' r, mul_sum]
    exact sum_congr rfl fun j _ => by ring

end SphereInterpolation

open SphereInterpolation QuadratureInnerProduct SphereSampling

/-- **Theorem (Interpolation Formula)**, `thm:SphereInterpolation` (`eq:SphereInterpolation`).

For every `F ∈ V_L` and every `r̂ ∈ S²`,
`F(r̂) = ∑_q w_q K_L(r̂, p̂_q) F(p̂_q) = ∑_i ∑_k w_{ik} K_L(r̂, p̂_{ik}) F(p̂_{ik})`. -/
theorem sphereInterpolation (L : ℕ) (node weight : Fin (L + 1) → ℝ)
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
    (hΦ : PhiCross Φ Ψ)
    -- `lem:SincKernelReproducing` (`eq:SincKernelReproducing`), componentwise
    (hrepr : ∀ F ∈ bandLimited L (normalized Φ) (normalized Ψ), ∀ (r : UnitSphere) (j : Fin 3),
      F r j = sphereIntegral fun s =>
        (sincKernel L (normalized Φ) (normalized Ψ) r s).mulVec (F s).ofLp j) :
    ∀ F ∈ bandLimited L (normalized Φ) (normalized Ψ), ∀ r : UnitSphere,
      (F r).ofLp = ∑ q : Fin (L + 1) × Fin (2 * L + 1), (samplingWeight weight q.1 q.2 : ℂ) •
          (sincKernel L (normalized Φ) (normalized Ψ) r (samplePt node q.1 q.2)).mulVec
            (F (samplePt node q.1 q.2)).ofLp ∧
      ∑ q : Fin (L + 1) × Fin (2 * L + 1), (samplingWeight weight q.1 q.2 : ℂ) •
          (sincKernel L (normalized Φ) (normalized Ψ) r (samplePt node q.1 q.2)).mulVec
            (F (samplePt node q.1 q.2)).ofLp =
        ∑ i : Fin (L + 1), ∑ k : Fin (2 * L + 1), (samplingWeight weight i k : ℂ) •
          (sincKernel L (normalized Φ) (normalized Ψ) r (samplePt node i k)).mulVec
            (F (samplePt node i k)).ofLp := by
  intro F hF r
  -- Second equality: `q` enumerates the pairs `(i, k)` (`eq:SpherePointsSingleIndex`).
  refine ⟨?_, Fintype.sum_prod_type _⟩
  funext j
  set Φn := normalized Φ
  set Ψn := normalized Ψ
  -- Rows of the kernel (`eq:InterpolationRowField`).
  set G : UnitSphere → EuclideanSpace ℂ (Fin 3) := ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
    (starRingEnd ℂ (Φn ℓ m r j) • Φn ℓ m + starRingEnd ℂ (Ψn ℓ m r j) • Ψn ℓ m) with hGdef
  have hG : G ∈ bandLimited L Φn Ψn :=
    sum_mem fun ℓ hℓ => sum_mem fun m hm =>
      add_mem (Submodule.smul_mem _ _ (mem_bandLimited L Φn Ψn ℓ hℓ m hm).1)
        (Submodule.smul_mem _ _ (mem_bandLimited L Φn Ψn ℓ hℓ m hm).2)
  -- `e_j^T K_L(r̂, ŝ) v = G_j(ŝ)^H v` (`eq:InterpolationRowProduct`).
  have hrow : ∀ (s : UnitSphere) (v : EuclideanSpace ℂ (Fin 3)),
      (sincKernel L Φn Ψn r s).mulVec v.ofLp j = herm (G s) v := by
    intro s v
    rw [sincKernel_mulVec_apply, hGdef]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, herm_eq_inner, sum_inner,
      inner_add_left, inner_smul_left, Complex.conj_conj]
    refine sum_congr rfl fun ℓ _ => sum_congr rfl fun m _ => ?_
    ring
  -- Quadrature (`eq:InterpolationComponent`), with `lem:SphereQuadrature` for `F` and `G_j`.
  obtain ⟨hquad, -⟩ :=
    (sphereQuadrature L node weight hmem hexact P N Φ Ψ hdiff hdeg hΨ hΦ).1 F hF G hG
  have h1 : (F r).ofLp j = sphereIntegral fun s => herm (G s) (F s) := by
    rw [show (F r).ofLp j = F r j from rfl, hrepr F hF r j]
    exact congrArg sphereIntegral (funext fun s => hrow s (F s))
  rw [h1, ← hquad, quadSum, Finset.sum_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, hrow]

/-- **Lemma (Range of the Interpolation Operator)**, `lem:InterpolationProjection`
(`eq:InterpolationProjection`).

The interpolation operator `I_L` is linear on the continuous tangential fields, every element
of `V_L` is a continuous tangential field, and every continuous tangential field `G` satisfies
`I_L G ∈ V_L`; moreover `I_L F = F` for every `F ∈ V_L`. -/
theorem interpolationProjection (L : ℕ) (node weight : Fin (L + 1) → ℝ)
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
    (hΦ : PhiCross Φ Ψ)
    -- `def:vsh`: the vector spherical harmonics are continuous on `S²`
    (hcont : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ m : ℤ, |m| ≤ ℓ → Continuous (Φ ℓ m) ∧ Continuous (Ψ ℓ m))
    -- `lem:SincKernelReproducing` (`eq:SincKernelReproducing`), componentwise
    (hrepr : ∀ F ∈ bandLimited L (normalized Φ) (normalized Ψ), ∀ (r : UnitSphere) (j : Fin 3),
      F r j = sphereIntegral fun s =>
        (sincKernel L (normalized Φ) (normalized Ψ) r s).mulVec (F s).ofLp j) :
    (∀ G H : UnitSphere → EuclideanSpace ℂ (Fin 3), IsContTangential G → IsContTangential H →
      ∀ a b : ℂ, IsContTangential (a • G + b • H) ∧
        interpolant L node weight (normalized Φ) (normalized Ψ) (a • G + b • H) =
          a • interpolant L node weight (normalized Φ) (normalized Ψ) G +
            b • interpolant L node weight (normalized Φ) (normalized Ψ) H) ∧
    (∀ F ∈ bandLimited L (normalized Φ) (normalized Ψ), IsContTangential F) ∧
    (∀ G : UnitSphere → EuclideanSpace ℂ (Fin 3), IsContTangential G →
      interpolant L node weight (normalized Φ) (normalized Ψ) G ∈
        bandLimited L (normalized Φ) (normalized Ψ)) ∧
    (∀ F ∈ bandLimited L (normalized Φ) (normalized Ψ),
      interpolant L node weight (normalized Φ) (normalized Ψ) F = F) := by
  set Φn := normalized Φ
  set Ψn := normalized Ψ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Linearity.
    intro G H hG hH a b
    refine ⟨(contTangential.add_mem (contTangential.smul_mem a hG)
      (contTangential.smul_mem b hH) :), ?_⟩
    funext r
    simp only [interpolant, Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, sum_add_distrib, WithLp.toLp_add]
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, Finset.smul_sum, Finset.smul_sum]
    congr 2 <;> exact sum_congr rfl fun q _ => smul_comm _ _ _
  · -- Band-limited far fields are continuous tangential fields.
    intro F hF
    have hle : bandLimited L Φn Ψn ≤ contTangential := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨⟨tag, ⟨ℓ, m⟩⟩, hx⟩, rfl⟩
      have hx' : (1 ≤ ℓ ∧ ℓ ≤ L) ∧ |m| ≤ ℓ := by
        simpa [vshIndex, mem_degreePairs] using hx
      obtain ⟨hcΦ, hcΨ⟩ := hcont ℓ hx'.1.1 m hx'.2
      have ht := vsh_tangential P N Φ Ψ hΨ hΦ ℓ hx'.1.1 m hx'.2 hcΨ
      -- the normalization is a constant factor
      have key : ∀ X : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3),
          IsContTangential (X ℓ m) → IsContTangential (normalized X ℓ m) := by
        intro X hX
        have : normalized X ℓ m = ((1 / Real.sqrt (ℓ * (ℓ + 1)) : ℝ) : ℂ) • X ℓ m := rfl
        rw [this]
        exact contTangential.smul_mem _ hX
      cases tag
      · exact key Ψ ⟨hcΨ, fun r => (ht r).1⟩
      · exact key Φ ⟨hcΦ, fun r => (ht r).2⟩
    exact hle hF
  · -- Range (`eq:InterpolantExpansion`).
    intro G _
    have hexp : interpolant L node weight Φn Ψn G =
        ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
          ((∑ q : Fin (L + 1) × Fin (2 * L + 1), (samplingWeight weight q.1 q.2 : ℂ) *
              herm (Φn ℓ m (samplePt node q.1 q.2)) (G (samplePt node q.1 q.2))) • Φn ℓ m +
            (∑ q : Fin (L + 1) × Fin (2 * L + 1), (samplingWeight weight q.1 q.2 : ℂ) *
              herm (Ψn ℓ m (samplePt node q.1 q.2)) (G (samplePt node q.1 q.2))) • Ψn ℓ m) := by
      funext r
      ext j
      simp only [interpolant, PiLp.toLp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sincKernel_mulVec_apply, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun m _ => sum_congr rfl fun q _ => ?_
      ring
    rw [hexp]
    exact sum_mem fun ℓ hℓ => sum_mem fun m hm =>
      add_mem (Submodule.smul_mem _ _ (mem_bandLimited L Φn Ψn ℓ hℓ m hm).1)
        (Submodule.smul_mem _ _ (mem_bandLimited L Φn Ψn ℓ hℓ m hm).2)
  · -- Identity on band-limited far fields (`eq:InterpolantIdentity`).
    intro F hF
    funext r
    have h := (sphereInterpolation L node weight hmem hexact P N Φ Ψ hdiff hdeg hΨ hΦ hrepr
      F hF r).1
    simp only [interpolant]
    rw [← h]

end Thesis
