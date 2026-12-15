/-
Lemma (Interpolation Formula in the Sampling Dictionary), proofs/24_SamplingDictionary.tex,
label `lem:InterpolationDictionary`.

Let `L ∈ ℕ` and let `F` be a continuous tangential field on `S²`.  For `q ∈ {1, …, Q_L}`, let
  `c^θ_q = w_q θ̂_q · F(p̂_q)`,   `c^φ_q = w_q φ̂_q · F(p̂_q)`.          (`eq:SamplingCoefficients`)
Then
  `I_L F = ∑_{q=1}^{Q_L} [c^θ_q d^θ_{L,q} + c^φ_q d^φ_{L,q}]`,          (`eq:InterpolationDictionary`)
where `d^θ_{L,q}(r̂) = K_L(r̂, p̂_q) θ̂_q` and `d^φ_{L,q}(r̂) = K_L(r̂, p̂_q) φ̂_q`
(`def:SamplingDictionary`, `eq:SamplingDictionary`).  In particular, only the `2 Q_L` elements
of level `L` of the sampling dictionary occur.

Theorem (Optimality of the Sampling Dictionary), same file, label `thm:SamplingDictionary`.

Let `FF(B_J) ⊆ H_∞` be the set of far fields and `D_samp` the sampling dictionary.  Then
  `γ_eff(FF(B_J), D_samp) = ∞ = γ*(FF(B_J))`,                        (`eq:SamplingDictionaryOptimal`)
and `FF(B_J)` is optimally representable by `D_samp` (`def:optimal_dictionary`).

Modelling.
* `S²` is `SphereSampling.UnitSphere`, `ℂ³` is `EuclideanSpace ℂ (Fin 3)` and `ℝ³` is
  `EuclideanSpace ℝ (Fin 3)`.  The vector sinc kernel `K_L` is `SphereSampling.sincKernel`
  (first line of `eq:SincKernel`), applied to a vector by `InterpolationBounds.kernelApply`, the
  interpolant `eq:InterpolationOperator` is `InterpolationBounds.interp`, and a tangential field
  is `InterpolationBounds.IsTangential` (`eq:ContinuousTangentialField`), all as in
  `ThesisLean/InterpolationBounds.lean`.  The normalized vector spherical harmonics `Φ_{ℓm}`,
  `Ψ_{ℓm}` are arbitrary functions `S² → ℂ³`.
* Sampling points and weights (`def:SpherePoints`) as in `ThesisLean/SphereSampling.lean`: the
  Gauss–Legendre nodes and weights `node weight : Fin (L+1) → ℝ`, the points
  `p̂_{ik} = samplingPoint node i k` with polar angle `θ_i = arccos node_i` and azimuth
  `φ_k = 2πk/(2L+1)`, the weights `w_{ik} = samplingWeight weight i k`.  The single index `q`
  of `eq:SpherePointsSingleIndex` ("the pairs `(i,k)` are numbered in a fixed order") is a
  bijection `ν : Fin Q_L ≃ Fin (L+1) × Fin (2L+1)`, `Q_L = (L+1)(2L+1)`
  (`eq:SamplingLevelSize`, `numPoints`); the thesis index `q` is `q - 1` in Lean.
  The vectors `θ̂_q`, `φ̂_q` are those of `eq:spherical_basis` at the polar angle and azimuth of
  `p̂_q` (`thetaHat`, `phiHat`), and `u · v = ∑ u_i v_i` is the bilinear dot product of a real
  vector `u` and `v ∈ ℂ³` (`dot`).  For the lemma, the nodes and weights may be arbitrary
  real numbers (the identity does not use the Gauss–Legendre properties).
* The far-field space is an abstract complex Hilbert space `H`, the far-field operator a
  continuous linear map `T : E →L[ℂ] H` on the space `E` of current densities, and the set of
  far fields is `FF(B_J) = {T J : ‖J‖ ≤ 1}` (`farSet`, `def:far_field_set`).  As in
  `ThesisLean/SingleIndexInterpError.lean`, the continuous tangential fields are mapped to `H`
  by a linear map `emb` (the class of a field in the far-field space); here they form the
  submodule `ctsTangential` of the functions `S² → ℂ³`.  The interpolation operator `I_L` is
  `emb` applied to the interpolant (`interpH`), and the elements `d^θ_{L,q}`, `d^φ_{L,q}` of the
  dictionary are `emb` of the functions above (`rem:SamplingDictionaryLevel`: they lie in
  `V_L`, hence are continuous tangential fields; this is proved from the continuity and
  tangentiality of `Φ_{ℓm}`, `Ψ_{ℓm}`).
* `def:SamplingDictionary`: the elements of level `L` are indexed by `(q, b)` with
  `q ∈ Fin Q_L` and `b = true` for `d^θ_{L,q}`, `b = false` for `d^φ_{L,q}`; the fixed order
  within a level is a bijection `ord L : Fin (2 Q_L) ≃ Fin Q_L × Bool`, and the dictionary is
  a sequence `φ : ℕ → H` with `φ (offset L + j) = (ord L j)-th element of level L` for
  `L ≥ 1`, `j < 2 Q_L`, where `offset L = ∑_{L'=1}^{L-1} 2 Q_{L'}` is the number of elements of
  the levels `1, …, L-1` (`IsSamplingDictionary`).  Since `offset 1 = 0` and
  `offset (L+1) = offset L + 2 Q_L`, the blocks of the levels cover `ℕ`, so this determines
  `φ`.  The Lean index `i` is the thesis index `i + 1`.
* `def:effective_exponent`, `def:optimal_dictionary`: `effError`, `effExp`,
  `OptimallyRepresentable` of `ThesisLean/NFTruncationBoundary.lean`, and `optExp` of
  `ThesisLean/CodeLength.lean`.
* The tail sums `S_L` are `tailSum` of `ThesisLean/SingleIndexInterpError.lean`.  `V_L` is an
  abstract closed subspace of `H` (as in `thm:InterpolationError`), with `V_0 = {0}`, so that
  `F_{≤0} = 0` (`def:FarFieldTail`).
* The radius `a`, the wavenumber `k` and the impedance `Z` enter only through the singular
  values, which are arbitrary real sequences `σ^TE_ℓ`, `σ^TM_ℓ` with the properties below.

Results used in their Lean form: `thm:InterpolationError` (`interpolationError`),
`lem:SpherePointsProperties` (`spherePointsProperties`), `lem:ExpBeatsPower`
(`expBeatsPower_nat`), `thm:OptimalExponentFF` (`optimalExponentFF`).  The hypotheses of these
Lean theorems that are thesis results without a Lean proof in this modelling are hypotheses
here.

Assumptions (results of other thesis statements, not formalized in this file).
For both results:
* `def:vsh`, `rem:VSHTangential` (`VSHFacts`): `Φ_{ℓm}`, `Ψ_{ℓm}` are continuous and
  tangential (only for the theorem; the lemma does not need them).
For the theorem:
* `lem:GaussLegendreExactness` (hypotheses of `spherePointsProperties`): the nodes are
  increasing and lie in `(-1, 1)`, the weights are positive, and the rule is exact for
  polynomials of degree at most `2L+1`.
* `thm:FFSingularValues`: `σ^TE_ℓ, σ^TM_ℓ > 0`, and the right singular vectors are
  orthonormal; `eq:VSHBasisFact` (`lem:vsh_orthonormal`): `Φ_{ℓm}`, `Ψ_{ℓm}` are orthonormal in
  `H` (as elements `ΦH`, `ΨH` of `H`).
* `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric`) with `q = 1/2`, in the form of the
  conclusion of its Lean version `ffSingularValuesGeometric` (as in `optimalExponentFF`).
* `rem:TailExpansion`, first statement of `eq:TailRepresentation` (for `L ≥ 1`).
* `lem:TailPointwise` (for all `L ∈ ℕ₀`): `F_{>L}` is a continuous tangential field with
  `|F_{>L}(r̂)|² ≤ S_L²/(4π)` (`eq:TailPointwise`).  With `L = 0` and `F_{>0} = F`
  (`eq:SamplingTailZero`, proved here from `V_0 = {0}`) this contains
  `lem:SamplingFarFieldContinuous`.
* `lem:InterpolationProjection` (`eq:InterpolationProjection`): `I_L G ∈ V_L`.
* `thm:SphereInterpolation`: `I_L G = G` for every continuous tangential `G` in `V_L`.
* `lem:AliasingBound` (`eq:AliasingBound`): `‖I_L G‖² ≤ ∑_q w_q |G(p̂_q)|²`.
* `cor:EllipsoidEntropy` and `lem:FarFieldRealEllipsoid` (hypotheses `hEntropy`, `hEll` of
  `optimalExponentFF`), stated in the real far-field space `H_∞^ℝ` (`def:RealFarFieldSpace`),
  i.e. `H` with the real inner product `Re ⟨·,·⟩` (`InnerProductSpace.rclikeToReal`).

Everything else is proved: the tangential decomposition `eq:SamplingTangentialComponents`
(orthonormality of `r̂, θ̂, φ̂` by the trigonometric identities), the chain
`eq:InterpolationDictionaryPointwise`, `rem:SamplingDictionaryLevel` (the elements are
continuous tangential fields in `V_L`), the bound `eq:SamplingSL` on the tail sums (with the
summability of the series), `eq:SamplingWeightBound`, `eq:SamplingCoefficientBound`, the
level `L_M` and `eq:SamplingLevelCount`, `eq:SamplingLevel`, `eq:SamplingIndexBound`, the
admissibility, `eq:SamplingLevelMaximal`, `eq:SamplingLevelLower`, `eq:SamplingErrorBound`,
`eq:SamplingDecayAgainstPower`, `γ_eff = ∞`, and the optimality.
-/
import ThesisLean.SingleIndexInterpError
import ThesisLean.InterpolationBounds
import ThesisLean.DecayAndFFExponent
import ThesisLean.NFTruncationBoundary
import ThesisLean.ExpBeatsPower

open Finset Filter Topology
open scoped ENNReal

namespace Thesis

namespace SamplingDictionary

open SphereSampling
open InterpolationBounds (kernelApply kernelApply_eq interp interp_mem_bandLimited
  kernelApply_mem_bandLimited continuous_of_mem_bandLimited tangential_of_mem_bandLimited
  IsTangential dotR dotR_add dotR_smul dotR_zero)

/-- The space `ℂ³`. -/
local notation "C3" => EuclideanSpace ℂ (Fin 3)

/-- The space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Spherical basis and dot product -/

/-- The vector `θ̂ = (cos θ cos φ, cos θ sin φ, -sin θ)` of `eq:spherical_basis`. -/
noncomputable def thetaHat (θ φ : ℝ) : R3 :=
  !₂[Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- The vector `φ̂ = (-sin φ, cos φ, 0)` of `eq:spherical_basis`. -/
noncomputable def phiHat (_θ φ : ℝ) : R3 :=
  !₂[-Real.sin φ, Real.cos φ, 0]

/-- A real vector as a vector of `ℂ³`. -/
noncomputable def ofR3 (u : R3) : C3 :=
  WithLp.toLp 2 fun i => ((u i : ℝ) : ℂ)

/-- The bilinear dot product `u · v = ∑_i u_i v_i` of `u ∈ ℝ³` and `v ∈ ℂ³`. -/
noncomputable def dot (u : R3) (v : C3) : ℂ :=
  ∑ i, ((u i : ℝ) : ℂ) * v i

theorem thetaHat_apply_zero (θ φ : ℝ) : thetaHat θ φ 0 = Real.cos θ * Real.cos φ := rfl
theorem thetaHat_apply_one (θ φ : ℝ) : thetaHat θ φ 1 = Real.cos θ * Real.sin φ := rfl
theorem thetaHat_apply_two (θ φ : ℝ) : thetaHat θ φ 2 = -Real.sin θ := rfl
theorem phiHat_apply_zero (θ φ : ℝ) : phiHat θ φ 0 = -Real.sin φ := rfl
theorem phiHat_apply_one (θ φ : ℝ) : phiHat θ φ 1 = Real.cos φ := rfl
theorem phiHat_apply_two (θ φ : ℝ) : phiHat θ φ 2 = 0 := rfl

theorem ofR3_apply (u : R3) (i : Fin 3) : ofR3 u i = ((u i : ℝ) : ℂ) := rfl

/-- `|θ̂| = 1`. -/
theorem norm_thetaHat (θ φ : ℝ) : ‖thetaHat θ φ‖ = 1 := by
  have h : ‖thetaHat θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, thetaHat_apply_zero,
      thetaHat_apply_one, thetaHat_apply_two]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]
  nlinarith [norm_nonneg (thetaHat θ φ)]

/-- `|φ̂| = 1`. -/
theorem norm_phiHat (θ φ : ℝ) : ‖phiHat θ φ‖ = 1 := by
  have h : ‖phiHat θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, phiHat_apply_zero,
      phiHat_apply_one, phiHat_apply_two]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  nlinarith [norm_nonneg (phiHat θ φ)]

/-- The tangential components (`eq:SamplingTangentialComponents`): if `v ∈ ℂ³` is orthogonal to
`r̂ = (sin θ cos φ, sin θ sin φ, cos θ)`, then `v = (θ̂ · v) θ̂ + (φ̂ · v) φ̂`, because
`r̂, θ̂, φ̂` is a real orthonormal basis of `ℝ³`. -/
theorem tangential_decomp (θ φ : ℝ) (v : C3) (h : dot (sphericalPoint θ φ) v = 0) :
    v = dot (thetaHat θ φ) v • ofR3 (thetaHat θ φ) + dot (phiHat θ φ) v • ofR3 (phiHat θ φ) := by
  have hθ : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hφ : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq φ
  simp only [dot, Fin.sum_univ_three, sphericalPoint_apply_zero, sphericalPoint_apply_one,
    sphericalPoint_apply_two] at h
  simp only [Complex.ofReal_mul] at h
  ext i
  fin_cases i
  · simp only [dot, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofR3_apply,
      thetaHat_apply_zero, thetaHat_apply_one, thetaHat_apply_two, phiHat_apply_zero,
      phiHat_apply_one, phiHat_apply_two, Fin.zero_eta, Fin.isValue]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
    linear_combination (↑(Real.sin θ) * ↑(Real.cos φ)) * h +
      (-(v 0) * (Real.cos φ : ℂ) ^ 2 - v 1 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ)) * hθ +
      (-(v 0)) * hφ
  · simp only [dot, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofR3_apply,
      thetaHat_apply_zero, thetaHat_apply_one, thetaHat_apply_two, phiHat_apply_zero,
      phiHat_apply_one, phiHat_apply_two, Fin.mk_one, Fin.isValue]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
    linear_combination (↑(Real.sin θ) * ↑(Real.sin φ)) * h +
      (-(v 1) * (Real.sin φ : ℂ) ^ 2 - v 0 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ)) * hθ +
      (-(v 1)) * hφ
  · simp only [dot, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofR3_apply,
      thetaHat_apply_zero, thetaHat_apply_one, thetaHat_apply_two, phiHat_apply_zero,
      phiHat_apply_one, phiHat_apply_two, Fin.reduceFinMk, Fin.isValue]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero]
    linear_combination (↑(Real.cos θ)) * h + (-(v 2)) * hθ

/-- `|u · v| ≤ |v|` for a real unit vector `u` (Cauchy–Schwarz inequality). -/
theorem norm_dot_le (u : R3) (hu : ‖u‖ = 1) (v : C3) : ‖dot u v‖ ≤ ‖v‖ := by
  have hinner : dot u v = inner ℂ (ofR3 u) v := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [ofR3_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hnorm : ‖ofR3 u‖ = ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [ofR3_apply, Complex.norm_real]
  rw [hinner]
  calc ‖inner ℂ (ofR3 u) v‖ ≤ ‖ofR3 u‖ * ‖v‖ := norm_inner_le_norm _ _
    _ = ‖v‖ := by rw [hnorm, hu, one_mul]

/-! ### Sampling points with a single index -/

/-- The number `Q_L = (L+1)(2L+1)` of sampling points with band limit `L`
(`eq:SamplingLevelSize`, `eq:SpherePointsNumber`). -/
def numPoints (L : ℕ) : ℕ := (L + 1) * (2 * L + 1)

section Points

variable {L : ℕ} (node weight : Fin (L + 1) → ℝ)
  (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1))

/-- The polar angle of the sampling point `p̂_q`. -/
noncomputable def polarQ (q : Fin (numPoints L)) : ℝ := polarAngle node (ν q).1

/-- The azimuth of the sampling point `p̂_q`. -/
noncomputable def azimQ (q : Fin (numPoints L)) : ℝ := azimuth (2 * L + 1) (ν q).2

/-- The sampling point `p̂_q = p̂_{ik}` (`eq:SpherePointsSingleIndex`), a point of `S²`. -/
noncomputable def point (q : Fin (numPoints L)) : UnitSphere :=
  ⟨samplingPoint node (ν q).1 (ν q).2, by
    rw [mem_sphere_zero_iff_norm]; exact norm_sphericalPoint _ _⟩

/-- The weight `w_q = w_{ik}` (`eq:SpherePointsSingleIndex`). -/
noncomputable def wt (q : Fin (numPoints L)) : ℝ := samplingWeight weight (ν q).1 (ν q).2

/-- The vector `θ̂_q` at the sampling point `p̂_q`. -/
noncomputable def thetaQ (q : Fin (numPoints L)) : R3 := thetaHat (polarQ node ν q) (azimQ ν q)

/-- The vector `φ̂_q` at the sampling point `p̂_q`. -/
noncomputable def phiQ (q : Fin (numPoints L)) : R3 := phiHat (polarQ node ν q) (azimQ ν q)

theorem point_coe (q : Fin (numPoints L)) :
    ((point node ν q : UnitSphere) : R3) = sphericalPoint (polarQ node ν q) (azimQ ν q) := rfl

end Points

/-! ### The elements of level `L` (`def:SamplingDictionary`) -/

section Level

variable (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (node weight : Fin (L + 1) → ℝ)
  (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1))

/-- The element `d^θ_{L,q}(r̂) = K_L(r̂, p̂_q) θ̂_q` (`eq:SamplingDictionary`). -/
noncomputable def dTheta (q : Fin (numPoints L)) : UnitSphere → C3 :=
  fun r => kernelApply L Φ Ψ r (point node ν q) (ofR3 (thetaQ node ν q))

/-- The element `d^φ_{L,q}(r̂) = K_L(r̂, p̂_q) φ̂_q` (`eq:SamplingDictionary`). -/
noncomputable def dPhi (q : Fin (numPoints L)) : UnitSphere → C3 :=
  fun r => kernelApply L Φ Ψ r (point node ν q) (ofR3 (phiQ node ν q))

variable {L}

/-- The coefficient `c^θ_q = w_q θ̂_q · F(p̂_q)` (`eq:SamplingCoefficients`). -/
noncomputable def coefTheta (G : UnitSphere → C3) (q : Fin (numPoints L)) : ℂ :=
  (wt weight ν q : ℂ) * dot (thetaQ node ν q) (G (point node ν q))

/-- The coefficient `c^φ_q = w_q φ̂_q · F(p̂_q)` (`eq:SamplingCoefficients`). -/
noncomputable def coefPhi (G : UnitSphere → C3) (q : Fin (numPoints L)) : ℂ :=
  (wt weight ν q : ℂ) * dot (phiQ node ν q) (G (point node ν q))

end Level

/-- The kernel applied to a vector is additive in the vector. -/
theorem kernelApply_add (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (r s : UnitSphere)
    (u v : C3) :
    kernelApply L Φ Ψ r s (u + v) = kernelApply L Φ Ψ r s u + kernelApply L Φ Ψ r s v := by
  simp only [kernelApply, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]

/-- The kernel applied to a vector is homogeneous in the vector. -/
theorem kernelApply_smul (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (r s : UnitSphere)
    (a : ℂ) (v : C3) :
    kernelApply L Φ Ψ r s (a • v) = a • kernelApply L Φ Ψ r s v := by
  simp only [kernelApply, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]

end SamplingDictionary

open SamplingDictionary SphereSampling
open InterpolationBounds (kernelApply interp IsTangential)

/-- **Lemma (Interpolation Formula in the Sampling Dictionary)**, `lem:InterpolationDictionary`
(`eq:InterpolationDictionary`): for a continuous tangential field `G` on `S²`,
`I_L G = ∑_{q} [c^θ_q d^θ_{L,q} + c^φ_q d^φ_{L,q}]`, with the coefficients
`eq:SamplingCoefficients`.  Only the `2 Q_L` elements `d^θ_{L,q}`, `d^φ_{L,q}` of level `L`
occur. -/
theorem interpolationDictionary (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (node weight : Fin (L + 1) → ℝ) (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1))
    (G : UnitSphere → EuclideanSpace ℂ (Fin 3)) (_hGc : Continuous G) (hG : IsTangential G) :
    interp L Φ Ψ (point node ν) (wt weight ν) G =
      ∑ q, (coefTheta node weight ν G q • dTheta L Φ Ψ node ν q +
        coefPhi node weight ν G q • dPhi L Φ Ψ node ν q) := by
  funext r
  simp only [interp, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  -- Tangential components (`eq:SamplingTangentialComponents`).
  have hdec : G (point node ν q) =
      dot (thetaQ node ν q) (G (point node ν q)) • ofR3 (thetaQ node ν q) +
        dot (phiQ node ν q) (G (point node ν q)) • ofR3 (phiQ node ν q) :=
    tangential_decomp (polarQ node ν q) (azimQ ν q) (G (point node ν q)) (hG (point node ν q))
  -- Interpolant (`eq:InterpolationDictionaryPointwise`), with the linearity of the
  -- matrix-vector product.
  conv_lhs => rw [hdec]
  rw [kernelApply_add, kernelApply_smul, kernelApply_smul, smul_add, smul_smul, smul_smul]
  rfl

namespace SamplingDictionary

/-- The space `ℂ³`. -/
local notation "C3" => EuclideanSpace ℂ (Fin 3)

open InterpolationBounds (kernelApply_mem_bandLimited continuous_of_mem_bandLimited
  tangential_of_mem_bandLimited interp_mem_bandLimited dotR dotR_add dotR_smul dotR_zero)

/-! ### Continuous tangential fields and the interpolation operator -/

/-- The continuous tangential fields on `S²` (`eq:ContinuousTangentialField`), a submodule of
the functions `S² → ℂ³`. -/
def ctsTangential : Submodule ℂ (UnitSphere → C3) where
  carrier := {G | Continuous G ∧ IsTangential G}
  add_mem' := fun {F G} hF hG => ⟨hF.1.add hG.1, fun r => by
    rw [Pi.add_apply, dotR_add, hF.2 r, hG.2 r, add_zero]⟩
  zero_mem' := ⟨continuous_const, fun r => dotR_zero r⟩
  smul_mem' := fun a G hG => ⟨hG.1.const_smul a, fun r => by
    rw [Pi.smul_apply, dotR_smul, hG.2 r, mul_zero]⟩

theorem mem_ctsTangential {G : UnitSphere → C3} :
    G ∈ ctsTangential ↔ Continuous G ∧ IsTangential G := Iff.rfl

/-- `def:vsh`, `rem:VSHTangential`: the functions `Φ_{ℓm}`, `Ψ_{ℓm}` are continuous and
tangential. -/
structure VSHFacts (Φ Ψ : ℕ → ℤ → UnitSphere → C3) : Prop where
  contΦ : ∀ ℓ m, Continuous (Φ ℓ m)
  contΨ : ∀ ℓ m, Continuous (Ψ ℓ m)
  tanΦ : ∀ ℓ m, IsTangential (Φ ℓ m)
  tanΨ : ∀ ℓ m, IsTangential (Ψ ℓ m)

variable {Φ Ψ : ℕ → ℤ → UnitSphere → C3}

/-- Every element of `V_L` is a continuous tangential field. -/
theorem VSHFacts.mem (h : VSHFacts Φ Ψ) (L : ℕ) {F : UnitSphere → C3}
    (hF : F ∈ bandLimited L Φ Ψ) : F ∈ ctsTangential :=
  mem_ctsTangential.mpr ⟨continuous_of_mem_bandLimited L Φ Ψ h.contΦ h.contΨ hF,
    tangential_of_mem_bandLimited L Φ Ψ h.tanΦ h.tanΨ hF⟩

theorem interp_add (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) {Q : ℕ} (p : Fin Q → UnitSphere)
    (w : Fin Q → ℝ) (F G : UnitSphere → C3) :
    interp L Φ Ψ p w (F + G) = interp L Φ Ψ p w F + interp L Φ Ψ p w G := by
  funext r
  simp only [interp, Pi.add_apply, kernelApply_add, smul_add, sum_add_distrib]

theorem interp_smul (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) {Q : ℕ} (p : Fin Q → UnitSphere)
    (w : Fin Q → ℝ) (a : ℂ) (G : UnitSphere → C3) :
    interp L Φ Ψ p w (a • G) = a • interp L Φ Ψ p w G := by
  funext r
  simp only [interp, Pi.smul_apply, Finset.smul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [kernelApply_smul, smul_comm]

/-- The interpolation operator `I_L` (`def:InterpolationOperator`) on the continuous tangential
fields; the interpolant lies in `V_L` and is therefore continuous and tangential. -/
noncomputable def interpOp (h : VSHFacts Φ Ψ) (L : ℕ) {Q : ℕ} (p : Fin Q → UnitSphere)
    (w : Fin Q → ℝ) : ctsTangential →ₗ[ℂ] ctsTangential where
  toFun G := ⟨interp L Φ Ψ p w G, h.mem L (interp_mem_bandLimited L Φ Ψ p w G)⟩
  map_add' F G := Subtype.ext (interp_add L Φ Ψ p w F G)
  map_smul' a G := Subtype.ext (interp_smul L Φ Ψ p w a G)

/-- The interpolation operator with values in the far-field space: `I_L G` as an element
of `H`, for the sampling points and weights with band limit `L`. -/
noncomputable def interpH {H : Type*} [AddCommGroup H] [Module ℂ H]
    (emb : ctsTangential →ₗ[ℂ] H) (h : VSHFacts Φ Ψ) (node weight : ∀ L : ℕ, Fin (L + 1) → ℝ)
    (ν : ∀ L : ℕ, Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1)) (L : ℕ) :
    ctsTangential →ₗ[ℂ] H :=
  emb ∘ₗ interpOp h L (point (node L) (ν L)) (wt (weight L) (ν L))

/-- The elements of level `L` (`def:SamplingDictionary`): `(q, true) ↦ d^θ_{L,q}`,
`(q, false) ↦ d^φ_{L,q}`; by `rem:SamplingDictionaryLevel` they lie in `V_L` and are
continuous tangential fields. -/
noncomputable def levelElem (h : VSHFacts Φ Ψ) (L : ℕ) (node : Fin (L + 1) → ℝ)
    (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1)) :
    Fin (numPoints L) × Bool → ctsTangential
  | (q, true) => ⟨dTheta L Φ Ψ node ν q, h.mem L (kernelApply_mem_bandLimited L Φ Ψ _ _)⟩
  | (q, false) => ⟨dPhi L Φ Ψ node ν q, h.mem L (kernelApply_mem_bandLimited L Φ Ψ _ _)⟩

/-- The coefficients `eq:SamplingCoefficients` of the elements of level `L`. -/
noncomputable def levelCoef {L : ℕ} (node weight : Fin (L + 1) → ℝ)
    (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1)) (G : UnitSphere → C3) :
    Fin (numPoints L) × Bool → ℂ
  | (q, true) => coefTheta node weight ν G q
  | (q, false) => coefPhi node weight ν G q

/-- `lem:InterpolationDictionary` as an identity of continuous tangential fields. -/
theorem interpOp_eq_sum (h : VSHFacts Φ Ψ) (L : ℕ) (node weight : Fin (L + 1) → ℝ)
    (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1)) (G : ctsTangential) :
    interpOp h L (point node ν) (wt weight ν) G =
      ∑ x, levelCoef node weight ν G x • levelElem h L node ν x := by
  have hG := mem_ctsTangential.mp G.2
  apply Subtype.ext
  rw [Submodule.coe_sum, Fintype.sum_prod_type]
  simp only [Submodule.coe_smul, Fintype.sum_bool, levelCoef, levelElem]
  exact interpolationDictionary L Φ Ψ node weight ν G hG.1 hG.2

/-- `|c^θ_q|, |c^φ_q| ≤ B` if `w_q |G(p̂_q)| ≤ B` (first two steps of
`eq:SamplingCoefficientBound`). -/
theorem levelCoef_le {L : ℕ} (node weight : Fin (L + 1) → ℝ)
    (ν : Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1)) (G : UnitSphere → C3)
    (x : Fin (numPoints L) × Bool) {B : ℝ}
    (hw0 : ∀ q, 0 ≤ wt weight ν q) (hB : ∀ q, wt weight ν q * ‖G (point node ν q)‖ ≤ B) :
    ‖levelCoef node weight ν G x‖ ≤ B := by
  obtain ⟨q, b⟩ := x
  cases b
  · simp only [levelCoef, coefPhi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 q)]
    exact (mul_le_mul_of_nonneg_left (norm_dot_le _ (norm_phiHat _ _) _) (hw0 q)).trans (hB q)
  · simp only [levelCoef, coefTheta, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 q)]
    exact (mul_le_mul_of_nonneg_left (norm_dot_le _ (norm_thetaHat _ _) _) (hw0 q)).trans (hB q)

/-! ### The sampling dictionary -/

/-- The number `∑_{L'=1}^{L-1} 2 Q_{L'}` of elements of the levels `1, …, L-1`. -/
def offset (L : ℕ) : ℕ := ∑ L' ∈ Ico 1 L, 2 * numPoints L'

/-- `φ` is the sampling dictionary `D_samp` (`def:SamplingDictionary`): the elements of all
levels `L ≥ 1`, ordered by increasing level and, within level `L`, in the fixed order
`ord L`.  The Lean index `offset L + j` is the thesis index `offset L + j + 1`. -/
def IsSamplingDictionary {H : Type*} (elem : ∀ L : ℕ, Fin (numPoints L) × Bool → H)
    (ord : ∀ L : ℕ, Fin (2 * numPoints L) ≃ Fin (numPoints L) × Bool) (φ : ℕ → H) : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ j : Fin (2 * numPoints L), φ (offset L + j) = elem L (ord L j)

/-- The set of far fields `FF(B_J) = {T J : ‖J‖ ≤ 1}` (`def:far_field_set`). -/
def farSet {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : E →L[ℂ] H) : Set H :=
  {F | ∃ J : E, ‖J‖ ≤ 1 ∧ T J = F}

/-- `L ≤ 2 Q_L` (`eq:SamplingLevelCount`). -/
theorem le_two_numPoints (L : ℕ) : L ≤ 2 * numPoints L := by
  unfold numPoints; nlinarith

/-- The indices of the elements of level `L` are at most `∑_{L'=1}^{L} 2 Q_{L'} ≤ L · 2 Q_L`
(`eq:SamplingIndexBound`), since `Q_L` increases in `L`. -/
theorem offset_add_le (L : ℕ) (hL : 1 ≤ L) :
    offset L + 2 * numPoints L ≤ L * (2 * numPoints L) := by
  have h : offset L ≤ (L - 1) * (2 * numPoints L) := by
    unfold offset
    calc ∑ L' ∈ Ico 1 L, 2 * numPoints L' ≤ ∑ _L' ∈ Ico 1 L, 2 * numPoints L :=
          sum_le_sum fun L' hL' => by
            have : L' ≤ L := (mem_Ico.mp hL').2.le
            unfold numPoints; gcongr
      _ = (L - 1) * (2 * numPoints L) := by rw [sum_const, Nat.card_Ico, smul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  nlinarith

/-- The level `L_M = max {L ∈ ℕ : 2 Q_L ≤ M}` for `M ≥ 12` (`eq:SamplingLevel`), with the
maximality `M < 2 Q_{L_M + 1}` (`eq:SamplingLevelMaximal`). -/
theorem exists_level (M : ℕ) (hM : 12 ≤ M) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 * numPoints L ≤ M ∧ M < 2 * numPoints (L + 1) := by
  have h1 : 2 * numPoints 1 ≤ M := (by decide : 2 * numPoints 1 ≤ 12).trans hM
  have hM1 : 1 ≤ M := by omega
  refine ⟨Nat.findGreatest (fun L => 2 * numPoints L ≤ M) M,
    Nat.le_findGreatest (P := fun L => 2 * numPoints L ≤ M) hM1 h1,
    Nat.findGreatest_spec (P := fun L => 2 * numPoints L ≤ M) hM1 h1, ?_⟩
  by_contra h
  rw [not_lt] at h
  have h2 := Nat.le_findGreatest (P := fun L => 2 * numPoints L ≤ M)
    ((le_two_numPoints _).trans h) h
  omega

/-- The shift `n ↦ n + L + 1` onto the degrees `ℓ > L`. -/
def shiftEquiv (L : ℕ) : ℕ ≃ {ℓ : ℕ // L < ℓ} where
  toFun n := ⟨n + L + 1, by omega⟩
  invFun ℓ := ℓ.1 - L - 1
  left_inv n := by show n + L + 1 - L - 1 = n; omega
  right_inv ℓ := Subtype.ext (by show ℓ.1 - L - 1 + L + 1 = ℓ.1; have := ℓ.2; omega)

/-- Step "Tail Sums" (`eq:SamplingSVHalf`, `eq:SamplingDegreeBound`, `eq:SamplingSL`): if
`0 < σ^TE_ℓ, σ^TM_ℓ ≤ C 2^{-ℓ}`, then the series `S_L²` converges and
`S_L² ≤ 4 C² 2^{-L}`. -/
theorem tailSum_bound {σTE σTM : ℕ → ℝ} {C : ℝ}
    (hTE0 : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hTM0 : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    (hb : ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ ≤ C * (1 / 2) ^ ℓ ∧ σTM ℓ ≤ C * (1 / 2) ^ ℓ) (L : ℕ) :
    Summable (fun ℓ : {ℓ : ℕ // L < ℓ} => tailTerm σTE σTM ℓ) ∧
      tailSumSq σTE σTM L ≤ 4 * C ^ 2 * (1 / 2) ^ L := by
  -- The terms: `(2ℓ+1)((σ^TE_ℓ)² + (σ^TM_ℓ)²) ≤ 2^{ℓ+1} · 2 C² 4^{-ℓ} = 4 C² 2^{-ℓ}`.
  have hterm : ∀ ℓ : ℕ, 1 ≤ ℓ → tailTerm σTE σTM ℓ ≤ 4 * C ^ 2 * (1 / 2) ^ ℓ := by
    intro ℓ hℓ
    -- `eq:SamplingDegreeBound`: `2ℓ+1 ≤ 2(1+ℓ) ≤ 2 · 2^ℓ`.
    have hdeg : (2 * (ℓ : ℝ) + 1) ≤ 2 ^ (ℓ + 1) := by
      have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
      have h2 : 2 * ℓ + 1 ≤ 2 ^ (ℓ + 1) := by rw [pow_succ]; omega
      exact_mod_cast h2
    set t : ℝ := (1 / 2) ^ ℓ with ht_def
    have ht : (2 : ℝ) ^ ℓ * t = 1 := by rw [ht_def, ← mul_pow]; norm_num
    have hsq : σTE ℓ ^ 2 + σTM ℓ ^ 2 ≤ 2 * (C * t) ^ 2 := by
      have a1 := pow_le_pow_left₀ (hTE0 ℓ hℓ).le (hb ℓ hℓ).1 2
      have a2 := pow_le_pow_left₀ (hTM0 ℓ hℓ).le (hb ℓ hℓ).2 2
      linarith
    have hnn : 0 ≤ σTE ℓ ^ 2 + σTM ℓ ^ 2 := by positivity
    calc tailTerm σTE σTM ℓ = (2 * ℓ + 1) * (σTE ℓ ^ 2 + σTM ℓ ^ 2) := rfl
      _ ≤ 2 ^ (ℓ + 1) * (2 * (C * t) ^ 2) := mul_le_mul hdeg hsq hnn (by positivity)
      _ = 4 * C ^ 2 * t := by rw [pow_succ]; linear_combination (4 * C ^ 2 * t) * ht
  have hnonneg : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 ≤ tailTerm σTE σTM ℓ := fun ℓ hℓ => by
    have := hTE0 ℓ hℓ; unfold tailTerm; positivity
  have hgeom : Summable fun n : ℕ => 4 * C ^ 2 * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeomS : Summable fun ℓ : {ℓ : ℕ // L < ℓ} => 4 * C ^ 2 * (1 / 2 : ℝ) ^ (ℓ : ℕ) :=
    hgeom.subtype (fun ℓ => L < ℓ)
  have hsum : Summable (fun ℓ : {ℓ : ℕ // L < ℓ} => tailTerm σTE σTM ℓ) :=
    hgeomS.of_nonneg_of_le (fun ℓ => hnonneg ℓ (by have := ℓ.2; omega))
      (fun ℓ => hterm ℓ (by have := ℓ.2; omega))
  refine ⟨hsum, ?_⟩
  -- The geometric series: `∑_{ℓ > L} 2^{-ℓ} = 2^{-L}`.
  have hval : ∑' ℓ : {ℓ : ℕ // L < ℓ}, 4 * C ^ 2 * (1 / 2 : ℝ) ^ (ℓ : ℕ) =
      4 * C ^ 2 * (1 / 2) ^ L := by
    rw [← (shiftEquiv L).tsum_eq, tsum_mul_left]
    have hg := tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have : ∑' n : ℕ, (1 / 2 : ℝ) ^ ((shiftEquiv L n : {ℓ : ℕ // L < ℓ}) : ℕ) = (1 / 2) ^ L := by
      calc ∑' n : ℕ, (1 / 2 : ℝ) ^ ((shiftEquiv L n : {ℓ : ℕ // L < ℓ}) : ℕ)
          = ∑' n : ℕ, (1 / 2 : ℝ) ^ (L + 1) * (1 / 2) ^ n := by
            congr 1; funext n; show (1 / 2 : ℝ) ^ (n + L + 1) = _; ring
        _ = (1 / 2) ^ (L + 1) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
        _ = (1 / 2) ^ L := by rw [hg, pow_succ]; ring
    rw [this]
  calc tailSumSq σTE σTM L = ∑' ℓ : {ℓ : ℕ // L < ℓ}, tailTerm σTE σTM ℓ := rfl
    _ ≤ ∑' ℓ : {ℓ : ℕ // L < ℓ}, 4 * C ^ 2 * (1 / 2 : ℝ) ^ (ℓ : ℕ) :=
        hsum.tsum_le_tsum (fun ℓ => hterm ℓ (by have := ℓ.2; omega)) hgeomS
    _ = 4 * C ^ 2 * (1 / 2) ^ L := hval

/-- The last steps of `eq:SamplingCoefficientBound`: `0 ≤ w ≤ 4π` and `x² ≤ C²/π` (that is,
`x ≤ 2C/√(4π)`) give `w x ≤ 4 √π C`. -/
theorem coef_le {w x C : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4 * Real.pi) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ C ^ 2 / Real.pi) (hC : 0 ≤ C) : w * x ≤ 4 * √Real.pi * C := by
  have hpi := Real.pi_pos
  have hs : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have h1 : (w * x) ^ 2 ≤ (4 * √Real.pi * C) ^ 2 := by
    calc (w * x) ^ 2 = w ^ 2 * x ^ 2 := by ring
      _ ≤ (4 * Real.pi) ^ 2 * (C ^ 2 / Real.pi) :=
          mul_le_mul (pow_le_pow_left₀ hw0 hw 2) hx (sq_nonneg _) (sq_nonneg _)
      _ = (4 * √Real.pi * C) ^ 2 := by
          have e : (4 * √Real.pi * C) ^ 2 = 16 * (√Real.pi) ^ 2 * C ^ 2 := by ring
          rw [e, hs]; field_simp; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

/-- Steps "Error" (`eq:SamplingLevelLower`, `eq:SamplingErrorBound`): if
`x² ≤ 2 S_L² ≤ 8 C² 2^{-L}` and `M < 4 (L+2)²`, then `x ≤ 4 √2 C 2^{-√M/4}`. -/
theorem error_bound {C x : ℝ} {L M : ℕ} (hC : 0 < C) (hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 8 * C ^ 2 * (1 / 2) ^ L) (hML : (M : ℝ) < 4 * ((L : ℝ) + 2) ^ 2) :
    x ≤ 4 * √2 * C * (1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ)) := by
  -- `√M < 2 (L+2)`, i.e. `L > √M/2 - 2` (`eq:SamplingLevelLower`).
  have hsqrt : √(M : ℝ) < 2 * ((L : ℝ) + 2) :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  have hLlow : √(M : ℝ) / 2 - 2 ≤ (L : ℝ) := by linarith
  -- `2^{-L} ≤ 2^{2 - √M/2} = 4 · 2^{-√M/2}`.
  have hpowL : (1 / 2 : ℝ) ^ L ≤ 4 * (1 / 2 : ℝ) ^ (√(M : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    calc (1 / 2 : ℝ) ^ (L : ℝ) ≤ (1 / 2 : ℝ) ^ (√(M : ℝ) / 2 - 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hLlow
      _ = (1 / 2 : ℝ) ^ (√(M : ℝ) / 2) / (1 / 2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_sub (by norm_num) _ _
      _ = 4 * (1 / 2 : ℝ) ^ (√(M : ℝ) / 2) := by
          rw [Real.rpow_two]; ring
  have hsq : ((1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ))) ^ 2 = (1 / 2 : ℝ) ^ (√(M : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have h2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hfinal : x ^ 2 ≤ (4 * √2 * C * (1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ))) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hsq, h2]
    calc x ^ 2 ≤ 8 * C ^ 2 * (1 / 2) ^ L := hx
      _ ≤ 8 * C ^ 2 * (4 * (1 / 2 : ℝ) ^ (√(M : ℝ) / 2)) := by gcongr
      _ = 4 ^ 2 * 2 * C ^ 2 * (1 / 2 : ℝ) ^ (√(M : ℝ) / 2) := by ring
  exact (pow_le_pow_iff_left₀ hx0 (by positivity) two_ne_zero).mp hfinal

/-- The coefficients of the admissible linear combination: `g j` at the index `off + j` of
the block `{off, …, off + n - 1}`, and `0` at all other indices. -/
def blockCoef (off n : ℕ) (g : Fin n → ℂ) (i : ℕ) : ℂ :=
  if h : off ≤ i ∧ i < off + n then g ⟨i - off, by omega⟩ else 0

theorem blockCoef_add (off n : ℕ) (g : Fin n → ℂ) (j : Fin n) :
    blockCoef off n g (off + j) = g j := by
  have := j.isLt
  unfold blockCoef
  split_ifs with h
  · congr 1
    ext
    simp
  · exact absurd ⟨by omega, by omega⟩ h

theorem blockCoef_of_not_mem (off n : ℕ) (g : Fin n → ℂ) (i : ℕ) (hi : i ∉ Ico off (off + n)) :
    blockCoef off n g i = 0 := by
  unfold blockCoef
  split_ifs with h
  · exact absurd (mem_Ico.mpr h) hi
  · rfl

theorem norm_blockCoef_le (off n : ℕ) (g : Fin n → ℂ) (i : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ j, ‖g j‖ ≤ B) : ‖blockCoef off n g i‖ ≤ B := by
  unfold blockCoef
  split_ifs
  · exact hg _
  · simpa using hB

end SamplingDictionary

open NFTruncationBoundary

/-- **Theorem (Optimality of the Sampling Dictionary)**, `thm:SamplingDictionary`
(`eq:SamplingDictionaryOptimal`): `γ_eff(FF(B_J), D_samp) = ∞ = γ*(FF(B_J))`, and `FF(B_J)` is
optimally representable by the sampling dictionary `D_samp`. -/
theorem samplingDictionary
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : E →L[ℂ] H) (σTE σTM : ℕ → ℝ) (vTE vTM : ℕ → ℤ → E) (ΦH ΨH : ℕ → ℤ → H)
    (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (emb : ctsTangential →ₗ[ℂ] H) (V : ℕ → Submodule ℂ H) [∀ L, (V L).HasOrthogonalProjection]
    (node weight : ∀ L : ℕ, Fin (L + 1) → ℝ)
    (ν : ∀ L : ℕ, Fin (numPoints L) ≃ Fin (L + 1) × Fin (2 * L + 1))
    (ord : ∀ L : ℕ, Fin (2 * numPoints L) ≃ Fin (numPoints L) × Bool) (φ : ℕ → H)
    -- `def:vsh`, `rem:VSHTangential`: `Φ_{ℓm}`, `Ψ_{ℓm}` are continuous and tangential
    (hVSH : VSHFacts Φ Ψ)
    -- `def:SamplingDictionary`: `φ` is the sampling dictionary
    (hφ : IsSamplingDictionary (fun L x => emb (levelElem hVSH L (node L) (ν L) x)) ord φ)
    -- `lem:GaussLegendreExactness` with `n = L + 1` (nodes and weights of `def:SpherePoints`)
    (hmono : ∀ L, StrictMono (node L)) (hmem : ∀ L i, node L i ∈ Set.Ioo (-1 : ℝ) 1)
    (hpos : ∀ L i, 0 < weight L i)
    (hexact : ∀ L, ∀ u : Polynomial ℝ, u.natDegree ≤ 2 * (L + 1) - 1 →
      ∫ t in (-1 : ℝ)..1, u.eval t = ∑ j, weight L j * u.eval (node L j))
    -- `thm:FFSingularValues`: positive singular values, orthonormal right singular vectors
    (hσTE : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hσTM : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    (hv : Orthonormal ℂ (Mode.sel vTE vTM))
    -- `eq:VSHBasisFact` (`lem:vsh_orthonormal`): `Φ_{ℓm}`, `Ψ_{ℓm}` are orthonormal in `H`
    (hu : Orthonormal ℂ (Mode.sel ΦH ΨH))
    -- `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric`) with `q = 1/2`
    (hGeom : ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ ≤ C * (1 / 2) ^ ℓ ∧ σTM ℓ ≤ C * (1 / 2) ^ ℓ)
    -- `V_0 = {0}`, so that `F_{≤0} = 0` (`def:FarFieldTail`)
    (hV0 : V 0 = ⊥)
    -- `rem:TailExpansion` (first statement of `eq:TailRepresentation`)
    (htail : ∀ J : E, ‖J‖ ≤ 1 → ∀ L, 1 ≤ L →
      HasSum (fun μ : {μ : Mode // L < μ.ℓ} =>
          (((Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) μ.1 : ℝ) : ℂ) *
            inner ℂ (Mode.sel vTE vTM μ.1) J) • Mode.sel ΦH ΨH μ.1)
        (T J - (V L).starProjection (T J)))
    -- `lem:TailPointwise` (`L ∈ ℕ₀`): `F_{>L}` is a continuous tangential field with
    -- `|F_{>L}(r̂)|² ≤ S_L²/(4π)` (`eq:TailPointwise`)
    (hpt : ∀ J : E, ‖J‖ ≤ 1 → ∀ L : ℕ, ∃ c : ctsTangential,
      emb c = T J - (V L).starProjection (T J) ∧
        ∀ r, ‖(c : UnitSphere → EuclideanSpace ℂ (Fin 3)) r‖ ^ 2 ≤
          tailSum σTE σTM L ^ 2 / (4 * Real.pi))
    -- `lem:InterpolationProjection` (`eq:InterpolationProjection`): `I_L G ∈ V_L`
    (hrange : ∀ L, 1 ≤ L → ∀ c : ctsTangential, interpH emb hVSH node weight ν L c ∈ V L)
    -- `thm:SphereInterpolation`: `I_L G = G` for continuous tangential `G ∈ V_L`
    (hrepro : ∀ L, 1 ≤ L → ∀ c : ctsTangential, emb c ∈ V L →
      interpH emb hVSH node weight ν L c = emb c)
    -- `lem:AliasingBound` (`eq:AliasingBound`)
    (halias : ∀ L, 1 ≤ L → ∀ c : ctsTangential,
      ‖interpH emb hVSH node weight ν L c‖ ^ 2 ≤
        ∑ q, wt (weight L) (ν L) q *
          ‖(c : UnitSphere → EuclideanSpace ℂ (Fin 3)) (point (node L) (ν L) q)‖ ^ 2)
    -- `cor:EllipsoidEntropy` in `H_∞^ℝ`: compactness and the upper bound of
    -- `eq:EllipsoidEntropy`
    (hEntropy : letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
      ∀ (e : ℕ → H) (σ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes σ →
        IsCompact (ellipsoid e σ) ∧ ∀ ε : ℝ, 0 < ε → ε < σ 0 →
          ∃ N : ℕ, coveringNumber ε (ellipsoid e σ) = N ∧
            Real.logb 2 N ≤ (countingFn σ (ε / 4) : ℝ) *
              Real.logb 2 (4 * √(countingFn σ (ε / 4) : ℝ) * σ 0 / ε + 1))
    -- `lem:FarFieldRealEllipsoid`
    (hEll : letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
      ∃ (e : ℕ → H) (τ : ℕ → ℝ) (deg : ℕ → ℕ), Orthonormal ℝ e ∧ IsSemiAxes τ ∧
        farSet T = ellipsoid e τ ∧
        (∀ i, 1 ≤ deg i ∧ (τ i = σTE (deg i) ∨ τ i = σTM (deg i))) ∧
        ∀ ℓ : ℕ, 1 ≤ ℓ → Set.ncard {i | deg i = ℓ} = 4 * (2 * ℓ + 1)) :
    effExp ℂ (farSet T) φ = ⊤ ∧ optExp (farSet T) = ⊤ ∧
      OptimallyRepresentable ℂ (farSet T) φ := by
  obtain ⟨Cg, hCg, hgeo⟩ := hGeom
  set Iop := interpH emb hVSH node weight ν with hIop
  -- `lem:SpherePointsProperties`: the weights are positive and sum to `4π`.
  have hw : ∀ L q, 0 < wt (weight L) (ν L) q := fun L q =>
    (spherePointsProperties L (node L) (weight L) (hmono L) (hmem L) (hpos L)
      (hexact L)).2.2.2.2.2.1 _ _
  have hwsum : ∀ L, ∑ q, wt (weight L) (ν L) q = 4 * Real.pi := fun L => by
    have h := (spherePointsProperties L (node L) (weight L) (hmono L) (hmem L) (hpos L)
      (hexact L)).2.2.2.2.2.2
    rw [← h, ← Fintype.sum_prod_type']
    exact Equiv.sum_comp (ν L) (fun x => samplingWeight (weight L) x.1 x.2)
  -- `eq:SamplingWeightBound`.
  have hwle : ∀ L q, wt (weight L) (ν L) q ≤ 4 * Real.pi := fun L q => by
    rw [← hwsum L]
    exact Finset.single_le_sum (fun q _ => (hw L q).le) (mem_univ q)
  -- Step "Tail Sums" (`eq:SamplingSL`).
  have hS := fun L => tailSum_bound hσTE hσTM hgeo L
  -- `eq:SamplingTailZero`: `F_{≤0} = 0`, so `F_{>0} = F`.
  have hproj0 : ∀ x : H, (V 0).starProjection x = 0 := fun x => by
    have h1 : (V 0).starProjection x ∈ V 0 := (V 0).starProjection_apply_mem x
    exact (Submodule.mem_bot ℂ).mp (hV0.le h1)
  have hcont : ∀ J : E, ‖J‖ ≤ 1 → ∃ c : ctsTangential, emb c = T J := fun J hJ => by
    obtain ⟨c, hc, -⟩ := hpt J hJ 0
    exact ⟨c, by rw [hc, hproj0, sub_zero]⟩
  -- `thm:InterpolationError` in its Lean form.
  have hIE := fun J hJ L hL => interpolationError T σTE σTM vTE vTM ΦH ΨH emb
    (fun c r => (c : UnitSphere → EuclideanSpace ℂ (Fin 3)) r) V Iop numPoints
    (fun L => point (node L) (ν L)) (fun L => wt (weight L) (ν L)) hσTE hσTM hv hu
    (fun L => (hS L).1) htail hcont (fun J hJ L _ => hpt J hJ L) hrange hrepro
    (fun L _ => hw L) (fun L _ => hwsum L) halias J hJ L hL
  -- The polynomial `π(M) = M² + ⌈4 √π C⌉` (`eq:SamplingPolynomial`).
  set πp : Polynomial ℝ :=
    Polynomial.X ^ 2 + Polynomial.C (((⌈4 * √Real.pi * Cg⌉ : ℤ) : ℝ)) with hπp
  have hπ : ∀ M : ℕ, πp.eval (M : ℝ) = (M : ℝ) ^ 2 + ((⌈4 * √Real.pi * Cg⌉ : ℤ) : ℝ) := by
    intro M; simp [hπp]
  have hceil : 4 * √Real.pi * Cg ≤ ((⌈4 * √Real.pi * Cg⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hcoef0 : 0 ≤ 4 * √Real.pi * Cg := by positivity
  -- Steps "Bounded Coefficients", "Admissibility" and "Error".
  have herr : ∀ M : ℕ, 12 ≤ M → effError ℂ (farSet T) φ πp M ≤
      ENNReal.ofReal (4 * √2 * Cg * (1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ))) := by
    intro M hM
    obtain ⟨L, hL1, hLM, hML⟩ := exists_level M hM
    refine iSup₂_le fun f hf => ?_
    obtain ⟨J, hJ, rfl⟩ := hf
    -- A continuous tangential representative of `F = F_{>0}` with `eq:TailPointwise`, `L = 0`.
    obtain ⟨c, hc, hcb⟩ := hpt J hJ 0
    rw [hproj0, sub_zero] at hc
    -- `eq:SamplingCoefficientBound`.
    have hS0 : tailSum σTE σTM 0 ^ 2 ≤ 4 * Cg ^ 2 := by
      rw [InterpError.tailSum_sq]; simpa using (hS 0).2
    have hcoef : ∀ x, ‖levelCoef (node L) (weight L) (ν L) c x‖ ≤ 4 * √Real.pi * Cg := by
      intro x
      refine levelCoef_le _ _ _ _ x (fun q => (hw L q).le) (fun q => ?_)
      refine coef_le (hw L q).le (hwle L q) (norm_nonneg _) ?_ hCg.le
      calc ‖(c : UnitSphere → EuclideanSpace ℂ (Fin 3)) (point (node L) (ν L) q)‖ ^ 2
          ≤ tailSum σTE σTM 0 ^ 2 / (4 * Real.pi) := hcb _
        _ ≤ 4 * Cg ^ 2 / (4 * Real.pi) := by gcongr
        _ = Cg ^ 2 / Real.pi := by field_simp
    -- `eq:SamplingLevel`, `eq:SamplingIndexBound`: the block of level `L` lies in
    -- `{0, …, M² - 1}` (thesis indices `1, …, M²`).
    have hLleM : L ≤ M := (le_two_numPoints L).trans hLM
    have hblock : offset L + 2 * numPoints L ≤ M * M :=
      (offset_add_le L hL1).trans (Nat.mul_le_mul hLleM hLM)
    have hsub : Ico (offset L) (offset L + 2 * numPoints L) ⊆ range (M * M) := fun i hi =>
      mem_range.mpr (by have := mem_Ico.mp hi; omega)
    -- Extension by indices with coefficient `0` to exactly `M` indices.
    obtain ⟨I, hBI, hIsub, hIcard⟩ := Finset.exists_subsuperset_card_eq (n := M) hsub
      (by rw [Nat.card_Ico]; omega) (by rw [card_range]; nlinarith)
    set g : Fin (2 * numPoints L) → ℂ := fun j => levelCoef (node L) (weight L) (ν L) c (ord L j)
      with hg
    set cf : ℕ → ℂ := blockCoef (offset L) (2 * numPoints L) g with hcf
    -- Admissibility.
    have hadm : Admissible ℂ πp M I cf := by
      refine ⟨hIcard, fun i hi => ?_, fun i _ => ?_⟩
      · have hi' : i + 1 ≤ M * M := mem_range.mp (hIsub hi)
        have hi'' : (i : ℝ) + 1 ≤ (M : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hi'
        rw [hπ]
        linarith
      · rw [hπ]
        have hM0 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
        exact (norm_blockCoef_le _ _ g i hcoef0 fun j => hcoef _).trans (by linarith)
    -- The admissible linear combination is the interpolant `I_{L_M} F`
    -- (`lem:InterpolationDictionary`).
    have hsum : ∑ i ∈ I, cf i • φ i = Iop L c := by
      rw [← Finset.sum_subset hBI (fun i _ hi => by
        rw [hcf, blockCoef_of_not_mem _ _ _ _ hi, zero_smul])]
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hterm : ∀ j : Fin (2 * numPoints L), cf (offset L + j) • φ (offset L + j) =
          levelCoef (node L) (weight L) (ν L) c (ord L j) •
            emb (levelElem hVSH L (node L) (ν L) (ord L j)) := by
        intro j
        rw [hφ L hL1 j, hcf, blockCoef_add]
      calc ∑ i ∈ range (2 * numPoints L), cf (offset L + i) • φ (offset L + i)
          = ∑ j : Fin (2 * numPoints L), cf (offset L + j) • φ (offset L + j) :=
            (Fin.sum_univ_eq_sum_range (fun i => cf (offset L + i) • φ (offset L + i)) _).symm
        _ = ∑ j : Fin (2 * numPoints L), levelCoef (node L) (weight L) (ν L) c (ord L j) •
              emb (levelElem hVSH L (node L) (ν L) (ord L j)) :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = ∑ x, levelCoef (node L) (weight L) (ν L) c x •
              emb (levelElem hVSH L (node L) (ν L) x) :=
            Equiv.sum_comp (ord L) (fun x => levelCoef (node L) (weight L) (ν L) c x •
              emb (levelElem hVSH L (node L) (ν L) x))
        _ = emb (∑ x, levelCoef (node L) (weight L) (ν L) c x •
              levelElem hVSH L (node L) (ν L) x) := by
            rw [map_sum]; simp only [map_smul]
        _ = Iop L c := by
            rw [hIop, interpH, LinearMap.comp_apply, interpOp_eq_sum]
    refine iInf_le_of_le I (iInf_le_of_le cf (iInf_le_of_le hadm ?_))
    rw [hsum, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    -- `eq:SamplingErrorBound` with `eq:InterpolationError` and `eq:SamplingSL`.
    obtain ⟨-, hie⟩ := hIE J hJ L hL1
    obtain ⟨h1, h2⟩ := hie c hc
    have hSL : tailSum σTE σTM L ^ 2 ≤ 4 * Cg ^ 2 * (1 / 2) ^ L := by
      rw [InterpError.tailSum_sq]; exact (hS L).2
    have hx : ‖T J - Iop L c‖ ^ 2 ≤ 8 * Cg ^ 2 * (1 / 2) ^ L := by linarith
    -- `eq:SamplingLevelMaximal`: `M < 2 Q_{L_M+1} ≤ 4 (L_M + 2)²`.
    have hML' : (M : ℝ) < 4 * ((L : ℝ) + 2) ^ 2 := by
      have h : M < 4 * (L + 2) ^ 2 := by
        have h0 := hML
        unfold numPoints at h0
        nlinarith
      exact_mod_cast h
    exact error_bound hCg (norm_nonneg _) hx hML'
  -- Step "Rate" (`eq:SamplingDecayAgainstPower`, `lem:ExpBeatsPower`).
  have hrate : ∀ γ : ℝ, 0 ≤ γ → EffRate ℂ (farSet T) φ πp γ := by
    intro γ _
    have hlim := expBeatsPower_nat (q := 1 / 2) (c := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) γ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
    have hM0 : (0 : ℝ) < ((max N 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max N 12)
    refine ⟨4 * √2 * Cg, by positivity, ((max N 12 : ℕ) : ℝ), hM0, fun M hM => ?_⟩
    have hM' : max N 12 < M := by exact_mod_cast hM
    have hM12 : 12 ≤ M := by omega
    have hMN : N ≤ M := by omega
    refine (herr M hM12).trans (ENNReal.ofReal_le_ofReal ?_)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hpow : 0 < (M : ℝ) ^ γ := Real.rpow_pos_of_pos hMpos γ
    have h1 : (M : ℝ) ^ γ * (1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ)) ≤ 1 := (hN M hMN).le
    have h2 : (1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ)) ≤ (M : ℝ) ^ (-γ) := by
      rw [Real.rpow_neg hMpos.le, ← one_div, le_div_iff₀ hpow]
      linarith [mul_comm ((M : ℝ) ^ γ) ((1 / 2 : ℝ) ^ ((1 / 4 : ℝ) * √(M : ℝ)))]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- `eq:SamplingEffectiveInfinite`: every `γ ≥ 0` is admitted, so `γ_eff = ∞`.
  have heff : effExp ℂ (farSet T) φ = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_sSup ⟨r, ⟨r.coe_nonneg, πp, hrate r r.coe_nonneg⟩, rfl⟩
  -- Step "Optimality": `thm:OptimalExponentFF` in its Lean form, nonemptiness.
  have hFF := @optimalExponentFF H _ (InnerProductSpace.rclikeToReal ℂ H) _ (farSet T) σTE σTM
    hEntropy ⟨Cg, hCg, hgeo⟩ hEll
  have hne : (farSet T).Nonempty := ⟨0, 0, by simp, by simp⟩
  exact ⟨heff, hFF.2.2, hne, hFF.1, heff.trans hFF.2.2.symm⟩

end Thesis
