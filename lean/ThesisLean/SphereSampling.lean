/-
Lemma (Properties of the Sampling Points and Weights), proofs/21_SphereQuadrature.tex,
label `lem:SpherePointsProperties`.

Let `L ∈ ℕ`, and let `p̂_{ik}`, `θ_i` and `w_{ik}` with `i ∈ {1, …, L+1}` and
`k ∈ {0, …, 2L}` be the sampling points, their polar angles and their weights
(Definition (Sampling Points and Weights), `def:SpherePoints`):
  `θ_i = arccos node_i`,  `φ_k = 2πk/(2L+1)`,  `w_{ik} = weight_i · 2π/(2L+1)`,
where `node_i = t_i` and `weight_i = λ_i` are the Gauss–Legendre nodes and weights of order
`L+1` (Lemma (Gauss–Legendre Quadrature), `lem:GaussLegendreExactness`), and `p̂_{ik}` is
the point of `S²` with polar angle `θ_i` and azimuth `φ_k`, i.e.
`p̂_{ik} = (sin θ_i cos φ_k, sin θ_i sin φ_k, cos θ_i)` (`eq:spherical_coords`).
Then the polar angles `θ_1, …, θ_{L+1}` are distinct and lie in the open interval `(0, π)`,
no sampling point is one of the two poles of `S²`, and the `Q = (L+1)(2L+1)` sampling points
are distinct.  Moreover, for every `i` and `k`,
  `w_{ik} > 0`  and  `∑_{i'=1}^{L+1} ∑_{k'=0}^{2L} w_{i'k'} = 4π`.

Corollary (Trace of the Vector Sinc Kernel on the Diagonal), proofs/20_SincKernel.tex,
label `cor:SincKernelTrace`.

Let `L ∈ ℕ`, let `V_L` be the space of band-limited far fields with band limit `L`
(`def:BandLimited`), and let `K_L` be the vector sinc kernel (`def:SincKernel`),
  `K_L(r̂, ŝ) = ∑_{ℓ=1}^{L} ∑_{m=-ℓ}^{ℓ} [Φ_{ℓm}(r̂) Φ_{ℓm}(ŝ)^H + Ψ_{ℓm}(r̂) Ψ_{ℓm}(ŝ)^H]`
with the normalized vector spherical harmonics `Φ_{ℓm}` and `Ψ_{ℓm}`.
Then, for every `r̂ ∈ S²`,  `tr K_L(r̂, r̂) = dim V_L / (4π)`.

Modelling.
* The Gauss–Legendre nodes and weights of order `L+1` are arbitrary functions
  `node weight : Fin (L+1) → ℝ` (index `i ∈ {1, …, L+1}` of the thesis is `i ∈ Fin (L+1)`,
  shifted by one); they are not constructed from the Legendre polynomial `P_{L+1}`.
  The azimuth index `k ∈ {0, …, 2L}` is `k ∈ Fin (2L+1)`, and `φ_k = azimuth (2L+1) k`
  of `ThesisLean.AzimuthExactness`.  The points lie in `EuclideanSpace ℝ (Fin 3)`, and the poles
  are `(0, 0, 1)` and `(0, 0, -1)`, the points with polar angle `0` and `π`.
* The normalized vector spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}` are arbitrary functions
  `Φ Ψ : ℕ → ℤ → S² → EuclideanSpace ℂ (Fin 3)`, with `S²` the unit sphere of
  `EuclideanSpace ℝ (Fin 3)`.  The kernel is defined by the first line of `eq:SincKernel`.
  `V_L` is the `ℂ`-span of the functions `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ`
  (`eq:BandLimited`) in the space of functions `S² → ℂ³`, and `dim V_L` is its `finrank`.

Assumptions (results of other thesis lemmas that are not formalized in Lean).
* `lem:GaussLegendreExactness`, `eq:GaussLegendreNodes`: the nodes are
  increasing and lie in `(-1, 1)`:
    `StrictMono node`,  `∀ i, node i ∈ (-1, 1)`.
* `lem:GaussLegendreExactness` (`eq:GaussLegendreExactness`): the weights are positive, and
  the rule integrates every polynomial of degree at most `2n-1 = 2L+1` exactly:
    `∀ i, 0 < weight i`,
    `∀ u : ℝ[X], natDegree u ≤ 2(L+1) - 1 → ∫_{-1}^{1} u(t) dt = ∑_j weight_j u(node_j)`.
* `cor:SincKernelDiagonal` (`eq:SincKernelDiagonal`): for every `ℓ ≥ 1` and `r̂ ∈ S²`,
    `∑_{m=-ℓ}^{ℓ} |Φ_{ℓm}(r̂)|² = ∑_{m=-ℓ}^{ℓ} |Ψ_{ℓm}(r̂)|² = (2ℓ+1)/(4π)`.
* `rem:VSHBasis` (orthonormality `eq:VSHBasisFact`), as used in `lem:BandLimitedBasis`: the
  functions `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ` are linearly independent (an
  orthonormal family is linearly independent).  The dimension
  `dim V_L = 2(L(L+2))` of `eq:BandLimitedDim` is then proved below (`finrank_bandLimited`),
  with the counting from `ThesisLean.DegreeSum`.

Everything else (the trigonometric facts on `arccos`, `cos`, `sin`, the distinctness of the
points, the counting of the points, the summation of the weights, the evaluation of the
integral of `1`, the trace of an outer product, the summation over the degrees and the
dimension count) is proved.
-/
import ThesisLean.AzimuthExactness
import ThesisLean.DegreeSum

open Finset

namespace Thesis

namespace SphereSampling

/-! ### Sampling points and weights (`def:SpherePoints`) -/

/-- The point of `S²` with polar angle `θ` and azimuth `φ` (`eq:spherical_coords`),
`(sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def sphericalPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The north pole `(0, 0, 1)` of `S²` (polar angle `0`). -/
noncomputable def northPole : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The south pole `(0, 0, -1)` of `S²` (polar angle `π`). -/
noncomputable def southPole : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, -1]

/-- The polar angles `θ_i = arccos node_i` (`eq:SpherePoints`). -/
noncomputable def polarAngle {L : ℕ} (node : Fin (L + 1) → ℝ) (i : Fin (L + 1)) : ℝ :=
  Real.arccos (node i)

/-- The sampling point `p̂_{ik}` with polar angle `θ_i` and azimuth `φ_k = 2πk/(2L+1)`
(`eq:SpherePoints`). -/
noncomputable def samplingPoint {L : ℕ} (node : Fin (L + 1) → ℝ) (i : Fin (L + 1))
    (k : Fin (2 * L + 1)) : EuclideanSpace ℝ (Fin 3) :=
  sphericalPoint (polarAngle node i) (azimuth (2 * L + 1) k)

/-- The weight `w_{ik} = weight_i · 2π/(2L+1)` (`eq:SpherePoints`). -/
noncomputable def samplingWeight {L : ℕ} (weight : Fin (L + 1) → ℝ) (i : Fin (L + 1))
    (_k : Fin (2 * L + 1)) : ℝ :=
  weight i * (2 * Real.pi / (2 * L + 1))

theorem sphericalPoint_apply_zero (θ φ : ℝ) :
    sphericalPoint θ φ 0 = Real.sin θ * Real.cos φ := rfl

theorem sphericalPoint_apply_one (θ φ : ℝ) :
    sphericalPoint θ φ 1 = Real.sin θ * Real.sin φ := rfl

theorem sphericalPoint_apply_two (θ φ : ℝ) :
    sphericalPoint θ φ 2 = Real.cos θ := rfl

/-- The point with polar angle `θ` and azimuth `φ` lies on `S²`. -/
theorem norm_sphericalPoint (θ φ : ℝ) : ‖sphericalPoint θ φ‖ = 1 := by
  have h : ‖sphericalPoint θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sphericalPoint_apply_zero,
      sphericalPoint_apply_one, sphericalPoint_apply_two]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]
  nlinarith [norm_nonneg (sphericalPoint θ φ)]

/-- Two equispaced azimuths `φ_k, φ_{k'}` with `k, k' ∈ {0, …, n-1}` that have the same
cosine and the same sine are equal, i.e. `k = k'`: both azimuths lie in `[0, 2π)`. -/
theorem azimuth_eq_of_cos_sin_eq (n : ℕ) (hn : 0 < n) (k k' : ℕ) (hk : k < n) (hk' : k' < n)
    (hc : Real.cos (azimuth n k) = Real.cos (azimuth n k'))
    (hs : Real.sin (azimuth n k) = Real.sin (azimuth n k')) : k = k' := by
  have hexp : Complex.exp ((azimuth n k : ℂ) * Complex.I) =
      Complex.exp ((azimuth n k' : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  -- `φ_k = φ_{k'} + 2πN`, hence `k = k' + N n`.
  have hre : azimuth n k = azimuth n k' + N * (2 * Real.pi) := by
    have := congrArg Complex.im hN
    simpa using this
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hreal : (k : ℝ) = k' + N * n := by
    simp only [azimuth] at hre
    field_simp at hre
    nlinarith [Real.pi_pos]
  have hint : (k : ℤ) = k' + N * n := by exact_mod_cast hreal
  -- `|k - k'| < n` forces `N = 0`.
  rcases lt_trichotomy N 0 with hN0 | hN0 | hN0
  · have : N * (n : ℤ) ≤ -n := by nlinarith
    omega
  · subst hN0; omega
  · have : (n : ℤ) ≤ N * n := by nlinarith
    omega

/-- The cosine of the polar angle `θ_i` is the node `node_i`. -/
theorem cos_polarAngle {L : ℕ} (node : Fin (L + 1) → ℝ)
    (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1) (i : Fin (L + 1)) :
    Real.cos (polarAngle node i) = node i :=
  Real.cos_arccos (hmem i).1.le (hmem i).2.le

/-- The polar angles lie in `(0, π)`. -/
theorem polarAngle_mem {L : ℕ} (node : Fin (L + 1) → ℝ)
    (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1) (i : Fin (L + 1)) :
    polarAngle node i ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (hmem i).2, Real.arccos_lt_pi.mpr (hmem i).1⟩

/-- The polar angles are distinct, since the nodes are distinct and `arccos` is injective on
`[-1, 1]`. -/
theorem polarAngle_injective {L : ℕ} (node : Fin (L + 1) → ℝ) (hmono : StrictMono node)
    (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1) : Function.Injective (polarAngle node) := by
  intro i i' h
  apply hmono.injective
  exact Real.arccos_injOn ⟨(hmem i).1.le, (hmem i).2.le⟩ ⟨(hmem i').1.le, (hmem i').2.le⟩ h

/-- Two angles in `[0, π]` with the same cosine are equal. -/
theorem eq_of_cos_eq {θ θ' : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (hθ' : θ' ∈ Set.Icc 0 Real.pi)
    (h : Real.cos θ = Real.cos θ') : θ = θ' :=
  Real.injOn_cos hθ hθ' h

end SphereSampling

open SphereSampling

/-- **Lemma (Properties of the Sampling Points and Weights)**, `lem:SpherePointsProperties`.

The polar angles `θ_i = arccos node_i` are distinct and lie in `(0, π)`, no sampling point is
a pole, the `Q = (L+1)(2L+1)` sampling points `p̂_{ik}` are distinct, the weights `w_{ik}` are
positive and sum to `4π` (`eq:SphereWeightsProperties`).  The hypotheses on `node` and
`weight` are `eq:GaussLegendreNodes` and `lem:GaussLegendreExactness` for `n = L+1`. -/
theorem spherePointsProperties (L : ℕ) (node weight : Fin (L + 1) → ℝ)
    -- `eq:GaussLegendreNodes` (`lem:GaussLegendreExactness`): `-1 < t_1 < ⋯ < t_{L+1} < 1`
    (hmono : StrictMono node) (hmem : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1)
    -- `lem:GaussLegendreExactness` with `n = L+1`
    (hpos : ∀ i, 0 < weight i)
    (hexact : ∀ u : Polynomial ℝ, u.natDegree ≤ 2 * (L + 1) - 1 →
      ∫ t in (-1 : ℝ)..1, u.eval t = ∑ j, weight j * u.eval (node j)) :
    Function.Injective (polarAngle node) ∧
    (∀ i, polarAngle node i ∈ Set.Ioo 0 Real.pi) ∧
    (∀ i k, samplingPoint node i k ≠ northPole ∧ samplingPoint node i k ≠ southPole) ∧
    Function.Injective (fun q : Fin (L + 1) × Fin (2 * L + 1) => samplingPoint node q.1 q.2) ∧
    (univ.image fun q : Fin (L + 1) × Fin (2 * L + 1) => samplingPoint node q.1 q.2).card =
      (L + 1) * (2 * L + 1) ∧
    (∀ i k, 0 < samplingWeight weight i k) ∧
    ∑ i, ∑ k : Fin (2 * L + 1), samplingWeight weight i k = 4 * Real.pi := by
  -- Polar angles: distinct and in `(0, π)`.
  have hinj := polarAngle_injective node hmono hmem
  have hθ := polarAngle_mem node hmem
  have hθIcc : ∀ i, polarAngle node i ∈ Set.Icc 0 Real.pi := fun i =>
    ⟨(hθ i).1.le, (hθ i).2.le⟩
  -- No sampling point is a pole: its third coordinate `cos θ_i` is neither `cos 0 = 1`
  -- nor `cos π = -1`, since `θ_i ∈ (0, π)`.
  have hpoles : ∀ i k, samplingPoint node i k ≠ northPole ∧
      samplingPoint node i k ≠ southPole := by
    intro i k
    constructor
    · intro h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp only [samplingPoint, sphericalPoint_apply_two] at h2
      have h0 : polarAngle node i = 0 :=
        eq_of_cos_eq (hθIcc i) ⟨le_rfl, Real.pi_pos.le⟩ (by rw [h2, Real.cos_zero]; rfl)
      exact (hθ i).1.ne' h0
    · intro h
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp only [samplingPoint, sphericalPoint_apply_two] at h2
      have hπ : polarAngle node i = Real.pi :=
        eq_of_cos_eq (hθIcc i) ⟨Real.pi_pos.le, le_rfl⟩ (by rw [h2, Real.cos_pi]; rfl)
      exact (hθ i).2.ne hπ
  -- Distinct points: different polar angles, or the same polar angle in `(0, π)` and
  -- different azimuths.
  have hpts : Function.Injective
      (fun q : Fin (L + 1) × Fin (2 * L + 1) => samplingPoint node q.1 q.2) := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ h
    simp only at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [samplingPoint, sphericalPoint_apply_zero, sphericalPoint_apply_one,
      sphericalPoint_apply_two] at h0 h1 h2
    -- Same polar angle.
    have hii' : i = i' := hinj (eq_of_cos_eq (hθIcc i) (hθIcc i') h2)
    subst hii'
    -- Same azimuth, since `sin θ_i > 0`.
    have hsin : 0 < Real.sin (polarAngle node i) :=
      Real.sin_pos_of_pos_of_lt_pi (hθ i).1 (hθ i).2
    have hc := mul_left_cancel₀ hsin.ne' h0
    have hs := mul_left_cancel₀ hsin.ne' h1
    have hkk' : (k : ℕ) = k' :=
      azimuth_eq_of_cos_sin_eq (2 * L + 1) (by omega) k k' k.isLt k'.isLt hc hs
    rw [Fin.ext hkk']
  refine ⟨hinj, hθ, hpoles, hpts, ?_, ?_, ?_⟩
  · -- Counting: `Q = (L+1)(2L+1)` distinct points.
    rw [card_image_of_injective _ hpts, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  · -- Positive weights.
    intro i k
    exact mul_pos (hpos i) (by positivity)
  · -- Sum of the weights (`eq:SphereWeightsSum`).
    have hsum : ∑ i, ∑ k : Fin (2 * L + 1), samplingWeight weight i k =
        2 * Real.pi * ∑ i, weight i := by
      simp only [samplingWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      field_simp
    have hone := hexact 1 (by simp)
    simp only [Polynomial.eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul]
      at hone
    rw [hsum, ← hone]
    ring

/-! ### Trace of the vector sinc kernel (`cor:SincKernelTrace`) -/

namespace SphereSampling

/-- The unit sphere `S²` in `ℝ³`. -/
abbrev UnitSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Vector sinc kernel `K_L(r̂, ŝ)` (`def:SincKernel`, first line of `eq:SincKernel`), the sum
of the outer products `Φ_{ℓm}(r̂) Φ_{ℓm}(ŝ)^H + Ψ_{ℓm}(r̂) Ψ_{ℓm}(ŝ)^H` of the normalized vector
spherical harmonics over `1 ≤ ℓ ≤ L` and `-ℓ ≤ m ≤ ℓ`. -/
noncomputable def sincKernel (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (r s : UnitSphere) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
    (Matrix.vecMulVec (Φ ℓ m r).ofLp (star (Φ ℓ m s).ofLp) +
      Matrix.vecMulVec (Ψ ℓ m r).ofLp (star (Ψ ℓ m s).ofLp))

/-- The functions `Φ_{ℓm}` (tag `true`) and `Ψ_{ℓm}` (tag `false`). -/
def vshFamily (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) :
    Bool × (Σ _ : ℕ, ℤ) → (UnitSphere → EuclideanSpace ℂ (Fin 3))
  | (true, ⟨ℓ, m⟩) => Φ ℓ m
  | (false, ⟨ℓ, m⟩) => Ψ ℓ m

/-- The index set of the spanning functions of `V_L`: a tag (`Φ` or `Ψ`) and a pair
`(ℓ, m)` with `1 ≤ ℓ ≤ L` and `|m| ≤ ℓ`. -/
def vshIndex (L : ℕ) : Finset (Bool × (Σ _ : ℕ, ℤ)) := univ ×ˢ degreePairs L

/-- The spanning functions `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ` of `V_L`. -/
def vshBasisFamily (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) :
    vshIndex L → (UnitSphere → EuclideanSpace ℂ (Fin 3)) :=
  fun x => vshFamily Φ Ψ x.1

/-- The space `V_L = span{Φ_{ℓm}, Ψ_{ℓm} : 1 ≤ ℓ ≤ L, |m| ≤ ℓ}` (`eq:BandLimited`). -/
noncomputable def bandLimited (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3)) :
    Submodule ℂ (UnitSphere → EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℂ (Set.range (vshBasisFamily L Φ Ψ))

/-- `dim V_L = 2 ∑_{ℓ=1}^{L} (2ℓ+1) = 2(L(L+2))` (`eq:BandLimitedDim`), for linearly
independent spanning functions. -/
theorem finrank_bandLimited (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    (hind : LinearIndependent ℂ (vshBasisFamily L Φ Ψ)) :
    Module.finrank ℂ (bandLimited L Φ Ψ) = 2 * ∑ ℓ ∈ Icc 1 L, (2 * ℓ + 1) ∧
      2 * ∑ ℓ ∈ Icc 1 L, (2 * ℓ + 1) = 2 * (L * (L + 2)) := by
  obtain ⟨hcard, hsum, hprod⟩ := degreeSum L
  refine ⟨?_, by rw [hsum, hprod]⟩
  rw [bandLimited, finrank_span_eq_card hind, Fintype.card_coe, vshIndex, card_product,
    card_univ, Fintype.card_bool, hcard]

/-- The trace of the outer product `v v^H` is `|v|²`. -/
theorem trace_vecMulVec_star (v : EuclideanSpace ℂ (Fin 3)) :
    Matrix.trace (Matrix.vecMulVec v.ofLp (star v.ofLp)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_vecMulVec, EuclideanSpace.norm_sq_eq, dotProduct]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

end SphereSampling

/-- **Corollary (Trace of the Vector Sinc Kernel on the Diagonal)**, `cor:SincKernelTrace`
(`eq:SincKernelTraceValue`): `tr K_L(r̂, r̂) = dim V_L / (4π)` for every `r̂ ∈ S²`.

The hypotheses are `eq:SincKernelDiagonal` (`cor:SincKernelDiagonal`) for the normalized vector
spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}`, and their linear independence (`rem:VSHBasis`), which
gives `dim V_L` (`lem:BandLimitedBasis`). -/
theorem sincKernelTrace (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → EuclideanSpace ℂ (Fin 3))
    -- `rem:VSHBasis`: the spanning functions of `V_L` are linearly independent
    (hind : LinearIndependent ℂ (vshBasisFamily L Φ Ψ))
    -- `cor:SincKernelDiagonal`
    (hΦ : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Φ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    (hΨ : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Ψ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    (r : UnitSphere) :
    Matrix.trace (sincKernel L Φ Ψ r r) =
      (Module.finrank ℂ (bandLimited L Φ Ψ) : ℂ) / (4 * Real.pi) := by
  -- The traces of the outer products are the squared norms (`eq:SincKernelTrace`, first step).
  have htrace : Matrix.trace (sincKernel L Φ Ψ r r) =
      ((∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (‖Φ ℓ m r‖ ^ 2 + ‖Ψ ℓ m r‖ ^ 2) : ℝ) : ℂ) := by
    simp only [sincKernel, Matrix.trace_sum, Matrix.trace_add, trace_vecMulVec_star]
    push_cast
    rfl
  -- Summation of `eq:SincKernelDiagonal` over the degrees (second step).
  have hdiag : ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (‖Φ ℓ m r‖ ^ 2 + ‖Ψ ℓ m r‖ ^ 2) =
      ∑ ℓ ∈ Icc 1 L, 2 * (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) := by
    refine sum_congr rfl fun ℓ hℓ => ?_
    have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
    rw [sum_add_distrib, hΦ ℓ hℓ1 r, hΨ ℓ hℓ1 r]
    ring
  -- `eq:BandLimitedDim` (third step).
  have hdim := (finrank_bandLimited L Φ Ψ hind).1
  rw [htrace, hdiag, hdim, ← sum_div, ← mul_sum]
  push_cast
  rfl

end Thesis
