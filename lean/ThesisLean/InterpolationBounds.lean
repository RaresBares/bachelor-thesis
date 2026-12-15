/-
Lemma (Aliasing Bound), proofs/23_InterpolationError.tex, label `lem:AliasingBound`.

Let `L ∈ ℕ`, let `p̂_q` and `w_q` with `q ∈ {1, …, Q}` be the sampling points and weights of
Definition (Sampling Points and Weights) (`def:SpherePoints`), and let `G` be a continuous
tangential field on `S²`.  Then
  `‖I_L G‖²_F ≤ ∑_{q=1}^{Q} w_q |G(p̂_q)|²`.                               (`eq:AliasingBound`)

Lemma (Pointwise Bound on the Tail), proofs/23_InterpolationError.tex, label
`lem:TailPointwise`.

Let `J ∈ B` (unit ball of the current densities), let `F := 𝓕J`, and let `x_{ℓm}, y_{ℓm} ∈ ℂ`
be the coefficients of Lemma (Expansion of the Tail) (`rem:TailExpansion`).  Let `L ∈ ℕ₀`,
and let `F_{>L}` and `S_L` be the tail of `F` above the band limit `L` and the tail sum
(`def:FarFieldTail`).  Then `F_{>L}` is a continuous tangential field on `S²`, the series
  `∑_{ℓ>L, m} [σ^TE_ℓ x_{ℓm} Φ_{ℓm} + σ^TM_ℓ y_{ℓm} Ψ_{ℓm}]`              (`eq:TailRepresentation`)
converges to `F_{>L}` absolutely and uniformly on `S²`, and every `r̂ ∈ S²` satisfies
  `|F_{>L}(r̂)|² ≤ S_L² / (4π)`.                                          (`eq:TailPointwise`)

Modelling.
* `S²` is the unit sphere `UnitSphere` of `EuclideanSpace ℝ (Fin 3)` and `ℂ³` is
  `EuclideanSpace ℂ (Fin 3)` (as in `ThesisLean.SphereSampling`).  The surface measure `dΩ`
  is a finite measure `μ` on `S²`; for the tail lemma it is also assumed to give every nonempty
  open set positive measure (`IsOpenPosMeasure`), the property of `dΩ` that the thesis proof
  uses.  The squared norm of `F` in the far-field space (`eq:ip_far_fields`) is
  `∫ |F(r̂)|² dΩ`, and the pointwise inner product `Y^H X` is `⟪Y, X⟫_ℂ` (Mathlib's inner
  product is conjugate-linear in the first argument).
* The normalized vector spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}` are arbitrary functions
  `Φ Ψ : ℕ → ℤ → S² → ℂ³`.  The vector sinc kernel `K_L` is `SphereSampling.sincKernel`
  (first line of `eq:SincKernel`, a `3 × 3` matrix), `V_L` is `SphereSampling.bandLimited`
  (`eq:BandLimited`), and `V_0 = {0}`.
* The sampling points and weights are finite families `p : Fin Q → S²`, `w : Fin Q → ℝ`; the
  interpolant `I_L G` is defined by `eq:InterpolationOperator`.
* A tangential field is a field with `r̂ · G(r̂) = ∑_i r̂_i G_i(r̂) = 0` (`eq:tangential`,
  `eq:ContinuousTangentialField`).  The tangential projection is
  `P_{r̂} v = v - (r̂^T v) r̂` (`eq:tangential_projection`), and the far field of a current
  density `J : ℝ³ → ℂ³` is `(𝓕J)(r̂) = c P_{r̂} ∫_{B_a} J(r') e^{-ik⟨r̂, r'⟩} dV'`
  (`eq:far_field_operator`) with an arbitrary constant `c ∈ ℂ` and arbitrary `k, a ∈ ℝ`.
* The singular values `σ^TE_ℓ`, `σ^TM_ℓ` are real sequences, the coefficients `x_{ℓm}`,
  `y_{ℓm}` are arbitrary complex numbers, and `S_L²` is `farFieldTailSumSq` of
  `ThesisLean.CodeLengthTail` (`eq:SL`, with values in `[0, ∞]`).  The series
  `eq:TailRepresentation` is summed over the degrees `ℓ = L+1, L+2, …`, each degree with its
  finite sum over the orders `m`; its partial sums are `tailPartialSum L n` (degrees
  `L+1, …, L+n`).
* `F_{≤L}` is a field `Fle ∈ V_L` (`def:FarFieldTail`: the orthogonal projection onto `V_L`
  lies in `V_L`, and `F_{≤0} = 0 ∈ V_0`), and `F_{>L} = 𝓕J - F_{≤L}` (`eq:FarFieldTail`).

Assumptions (results of other thesis statements that are not formalized in Lean).
* `def:vsh`, `rem:VSHTangential`: `Φ_{ℓm}`, `Ψ_{ℓm}` are continuous (both lemmas) and
  tangential (tail lemma).
* `lem:SpherePointsProperties` (`eq:SphereWeightsProperties`): `w_q > 0`.
* `lem:SincKernelReproducing` (`eq:SincKernelReproducing`): for `F ∈ V_L` and `r̂ ∈ S²`,
  `F(r̂) = ∫ K_L(r̂, ŝ) F(ŝ) dΩ(ŝ)`.
* `cor:DiscreteInnerProduct` (`eq:DiscreteInnerProduct`): for `X, Y ∈ V_L`,
  `∫ Y^H X dΩ = ∑_q w_q Y(p̂_q)^H X(p̂_q)`.
* `cor:SincKernelDiagonal` (`eq:SincKernelDiagonal`): for `ℓ ≥ 1`,
  `∑_m |Φ_{ℓm}(r̂)|² = ∑_m |Ψ_{ℓm}(r̂)|² = (2ℓ+1)/(4π)`.
* `thm:FFSingularValues` and `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric`), the
  hypotheses of `tailSumFinite` (`lem:TailSumFinite`, formalized in
  `ThesisLean.CodeLengthTail`): `σ^TE_ℓ, σ^TM_ℓ ≥ 0` and `σ^TE_ℓ, σ^TM_ℓ ≤ C q^ℓ` for
  `ℓ ≥ 1`, with `C > 0`, `0 < q < 1`.
* `def:currents`: `J` is square integrable on `B_a`.
* `rem:TailExpansion` (`eq:TailRepresentation`): the series converges to `F_{>L}` in the
  far-field space, `∫ |F_{>L} - (partial sum)|² dΩ → 0`, and the coefficients satisfy the
  Bessel inequality `∑_{ℓ,m} (|x_{ℓm}|² + |y_{ℓm}|²) ≤ ‖J‖² ≤ 1` (stated for all partial sums
  over the degrees `1, …, N`).

Everything else is proved: the Hermitian symmetry of the kernel, that the interpolant lies in
`V_L` (`eq:InterpolationProjection`, first part), the exchange of the finite sums with the
integral, the continuity and tangentiality of `𝓕J` (dominated convergence), of `F_{≤L}` and
of `F_{>L}`, the Cauchy–Schwarz bounds `eq:PointwiseSeriesTail`, `eq:PointwiseTailBound`, the
absolute and uniform convergence, and the identification of the sum of the series with
`F_{>L}` at every point.

Remark on the aliasing lemma: the Lean statement holds for every function `G : S² → ℂ³`; the
continuity and tangentiality of `G` are needed in the thesis only so that `I_L G` is defined
by `def:InterpolationOperator`, and the proof does not use them.
-/
import ThesisLean.SphereSampling
import ThesisLean.CodeLengthTail

open Finset MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Thesis

namespace InterpolationBounds

open SphereSampling

/-- The space `ℂ³`. -/
local notation "C3" => EuclideanSpace ℂ (Fin 3)

/-- The space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The kernel, the interpolant and band-limited fields -/

section Kernel

variable (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3)

/-- The vector `K_L(r̂, ŝ) v`, the kernel matrix `sincKernel` of `eq:SincKernel` applied to
`v ∈ ℂ³`. -/
noncomputable def kernelApply (r s : UnitSphere) (v : C3) : C3 :=
  WithLp.toLp 2 ((sincKernel L Φ Ψ r s).mulVec v.ofLp)

/-- `K_L(r̂, ŝ) v = ∑_{ℓ,m} [Φ_{ℓm}(r̂) (Φ_{ℓm}(ŝ)^H v) + Ψ_{ℓm}(r̂) (Ψ_{ℓm}(ŝ)^H v)]`. -/
theorem kernelApply_eq (r s : UnitSphere) (v : C3) :
    kernelApply L Φ Ψ r s v = ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (⟪Φ ℓ m s, v⟫_ℂ • Φ ℓ m r + ⟪Ψ ℓ m s, v⟫_ℂ • Ψ ℓ m r) := by
  have hdot : ∀ a b : C3, ⟪b, v⟫_ℂ • a =
      WithLp.toLp 2 ((Matrix.vecMulVec a.ofLp (star b.ofLp)).mulVec v.ofLp) := by
    intro a b
    rw [Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    ext i
    simp [mul_comm]
  simp only [kernelApply, sincKernel, Matrix.sum_mulVec, Matrix.add_mulVec, WithLp.toLp_sum,
    WithLp.toLp_add, hdot]

/-- The Hermitian symmetry of the kernel (`eq:SincKernelProperties`) in the form
`(K_L(ŝ, r̂) u)^H v = u^H K_L(r̂, ŝ) v`. -/
theorem inner_kernelApply (r s : UnitSphere) (u v : C3) :
    ⟪kernelApply L Φ Ψ s r u, v⟫_ℂ = ⟪u, kernelApply L Φ Ψ r s v⟫_ℂ := by
  rw [kernelApply_eq, kernelApply_eq, sum_inner, inner_sum]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [sum_inner, inner_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_conj_symm, inner_conj_symm]
  ring

/-- The interpolant `(I_L G)(r̂) = ∑_q w_q K_L(r̂, p̂_q) G(p̂_q)` (`eq:InterpolationOperator`). -/
noncomputable def interp {Q : ℕ} (p : Fin Q → UnitSphere) (w : Fin Q → ℝ)
    (G : UnitSphere → C3) (r : UnitSphere) : C3 :=
  ∑ q, (w q : ℂ) • kernelApply L Φ Ψ r (p q) (G (p q))

/-- `Φ_{ℓm} ∈ V_L` for `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ`. -/
theorem Φ_mem_bandLimited {ℓ : ℕ} (hℓ : ℓ ∈ Icc 1 L) {m : ℤ} (hm : m ∈ Icc (-(ℓ : ℤ)) ℓ) :
    Φ ℓ m ∈ bandLimited L Φ Ψ := by
  have hi : ((true, ⟨ℓ, m⟩) : Bool × (Σ _ : ℕ, ℤ)) ∈ vshIndex L := by
    simp only [vshIndex, mem_product, mem_univ, true_and, degreePairs, mem_sigma]
    exact ⟨hℓ, hm⟩
  exact Submodule.subset_span ⟨⟨_, hi⟩, rfl⟩

/-- `Ψ_{ℓm} ∈ V_L` for `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ`. -/
theorem Ψ_mem_bandLimited {ℓ : ℕ} (hℓ : ℓ ∈ Icc 1 L) {m : ℤ} (hm : m ∈ Icc (-(ℓ : ℤ)) ℓ) :
    Ψ ℓ m ∈ bandLimited L Φ Ψ := by
  have hi : ((false, ⟨ℓ, m⟩) : Bool × (Σ _ : ℕ, ℤ)) ∈ vshIndex L := by
    simp only [vshIndex, mem_product, mem_univ, true_and, degreePairs, mem_sigma]
    exact ⟨hℓ, hm⟩
  exact Submodule.subset_span ⟨⟨_, hi⟩, rfl⟩

/-- For fixed `ŝ` and `v`, the field `r̂ ↦ K_L(r̂, ŝ) v` lies in `V_L` (`eq:SincKernel`). -/
theorem kernelApply_mem_bandLimited (s : UnitSphere) (v : C3) :
    (fun r => kernelApply L Φ Ψ r s v) ∈ bandLimited L Φ Ψ := by
  have h : (fun r => kernelApply L Φ Ψ r s v) = ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (⟪Φ ℓ m s, v⟫_ℂ • Φ ℓ m + ⟪Ψ ℓ m s, v⟫_ℂ • Ψ ℓ m) := by
    funext r
    simp only [kernelApply_eq, Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
  rw [h]
  refine Submodule.sum_mem _ fun ℓ hℓ => Submodule.sum_mem _ fun m hm => ?_
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Φ_mem_bandLimited L Φ Ψ hℓ hm))
    (Submodule.smul_mem _ _ (Ψ_mem_bandLimited L Φ Ψ hℓ hm))

/-- The interpolant lies in `V_L` (`eq:InterpolationProjection`, first part). -/
theorem interp_mem_bandLimited {Q : ℕ} (p : Fin Q → UnitSphere) (w : Fin Q → ℝ)
    (G : UnitSphere → C3) : interp L Φ Ψ p w G ∈ bandLimited L Φ Ψ := by
  have h : interp L Φ Ψ p w G = ∑ q, (w q : ℂ) • fun r => kernelApply L Φ Ψ r (p q) (G (p q)) := by
    funext r
    simp only [interp, Finset.sum_apply, Pi.smul_apply]
  rw [h]
  exact Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (kernelApply_mem_bandLimited L Φ Ψ (p q) (G (p q)))

/-- Every element of `V_L` is continuous if the `Φ_{ℓm}`, `Ψ_{ℓm}` are continuous. -/
theorem continuous_of_mem_bandLimited (hΦ : ∀ ℓ m, Continuous (Φ ℓ m))
    (hΨ : ∀ ℓ m, Continuous (Ψ ℓ m)) {F : UnitSphere → C3} (hF : F ∈ bandLimited L Φ Ψ) :
    Continuous F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨⟨b, ⟨ℓ, m⟩⟩, _⟩, rfl⟩ := hx
    cases b
    · exact hΨ ℓ m
    · exact hΦ ℓ m
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

/-- For a continuous `f`, the field `r̂ ↦ K_L(ŝ, r̂) f(r̂)` is continuous. -/
theorem continuous_kernelApply_right (hΦ : ∀ ℓ m, Continuous (Φ ℓ m))
    (hΨ : ∀ ℓ m, Continuous (Ψ ℓ m)) (s : UnitSphere) {f : UnitSphere → C3}
    (hf : Continuous f) : Continuous fun r => kernelApply L Φ Ψ s r (f r) := by
  simp only [kernelApply_eq]
  refine continuous_finsetSum _ fun ℓ _ => continuous_finsetSum _ fun m _ => ?_
  have h1 := hΦ ℓ m
  have h2 := hΨ ℓ m
  fun_prop

end Kernel

/-- A continuous function on `S²` is integrable for a finite measure. -/
theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] (μ : Measure UnitSphere)
    [IsFiniteMeasure μ] {f : UnitSphere → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `⟪∫ f, c⟫ = ∫ ⟪f, c⟫` for an integrable `f`. -/
theorem inner_integral_left (μ : Measure UnitSphere) {f : UnitSphere → C3}
    (hf : Integrable f μ) (c : C3) : ⟪∫ r, f r ∂μ, c⟫_ℂ = ∫ r, ⟪f r, c⟫_ℂ ∂μ := by
  rw [← inner_conj_symm, ← integral_inner hf c, ← integral_conj]
  simp_rw [inner_conj_symm]

/-! ### Lemma `lem:AliasingBound` -/

/-- **Lemma (Aliasing Bound)**, `lem:AliasingBound` (`eq:AliasingBound`):
`‖I_L G‖²_F ≤ ∑_q w_q |G(p̂_q)|²`.

Hypotheses: the continuity of the normalized vector spherical harmonics (`def:vsh`), the
positivity of the weights (`lem:SpherePointsProperties`), the reproducing property
(`lem:SincKernelReproducing`) and the discrete inner product (`cor:DiscreteInnerProduct`). -/
theorem aliasingBound (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (μ : Measure UnitSphere)
    [IsFiniteMeasure μ]
    -- `def:vsh`: the normalized vector spherical harmonics are continuous
    (hΦc : ∀ ℓ m, Continuous (Φ ℓ m)) (hΨc : ∀ ℓ m, Continuous (Ψ ℓ m))
    {Q : ℕ} (p : Fin Q → UnitSphere) (w : Fin Q → ℝ)
    -- `lem:SpherePointsProperties`: positive weights
    (hw : ∀ q, 0 < w q)
    -- `lem:SincKernelReproducing` (`eq:SincKernelReproducing`)
    (hrep : ∀ F ∈ bandLimited L Φ Ψ, ∀ r, F r = ∫ s, kernelApply L Φ Ψ r s (F s) ∂μ)
    -- `cor:DiscreteInnerProduct` (`eq:DiscreteInnerProduct`)
    (hdisc : ∀ X ∈ bandLimited L Φ Ψ, ∀ Y ∈ bandLimited L Φ Ψ,
      ∫ r, ⟪Y r, X r⟫_ℂ ∂μ = ∑ q, (w q : ℂ) * ⟪Y (p q), X (p q)⟫_ℂ)
    (G : UnitSphere → C3) :
    ∫ r, ‖interp L Φ Ψ p w G r‖ ^ 2 ∂μ ≤ ∑ q, w q * ‖G (p q)‖ ^ 2 := by
  set IG := interp L Φ Ψ p w G with hIGdef
  -- The interpolant lies in `V_L` (`eq:InterpolationProjection`) and is continuous.
  have hIG : IG ∈ bandLimited L Φ Ψ := interp_mem_bandLimited L Φ Ψ p w G
  have hIGc : Continuous IG := continuous_of_mem_bandLimited L Φ Ψ hΦc hΨc hIG
  -- Mixed term (`eq:AliasingMixed`).
  have hmixed : ∑ q, (w q : ℂ) * ⟪IG (p q), G (p q)⟫_ℂ = ((∫ r, ‖IG r‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    calc ∑ q, (w q : ℂ) * ⟪IG (p q), G (p q)⟫_ℂ
        = ∑ q, (w q : ℂ) * ⟪∫ r, kernelApply L Φ Ψ (p q) r (IG r) ∂μ, G (p q)⟫_ℂ := by
          refine sum_congr rfl fun q _ => ?_
          rw [← hrep IG hIG (p q)]
      _ = ∑ q, (w q : ℂ) * ∫ r, ⟪kernelApply L Φ Ψ (p q) r (IG r), G (p q)⟫_ℂ ∂μ := by
          refine sum_congr rfl fun q _ => ?_
          rw [inner_integral_left μ (integrable_of_continuous μ
            (continuous_kernelApply_right L Φ Ψ hΦc hΨc (p q) hIGc))]
      -- `eq:AliasingKernelHermitian`
      _ = ∑ q, (w q : ℂ) * ∫ r, ⟪IG r, kernelApply L Φ Ψ r (p q) (G (p q))⟫_ℂ ∂μ := by
          simp_rw [inner_kernelApply]
      -- exchange of the finite sum with the integral
      _ = ∫ r, ∑ q, (w q : ℂ) * ⟪IG r, kernelApply L Φ Ψ r (p q) (G (p q))⟫_ℂ ∂μ := by
          rw [integral_finsetSum]
          · simp_rw [integral_const_mul]
          · intro q _
            refine integrable_of_continuous μ (continuous_const.mul (hIGc.inner ?_))
            exact continuous_of_mem_bandLimited L Φ Ψ hΦc hΨc
              (kernelApply_mem_bandLimited L Φ Ψ (p q) (G (p q)))
      -- `eq:InterpolationOperator`
      _ = ∫ r, ⟪IG r, IG r⟫_ℂ ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          show _ = ⟪IG r, interp L Φ Ψ p w G r⟫_ℂ
          rw [interp, inner_sum]
          simp_rw [inner_smul_right]
      _ = ∫ r, ((‖IG r‖ ^ 2 : ℝ) : ℂ) ∂μ := by
          simp_rw [inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
      _ = _ := integral_complex_ofReal
  -- Quadratic term in the interpolant (`eq:AliasingPure`).
  have hpure : ∑ q, w q * ‖IG (p q)‖ ^ 2 = ∫ r, ‖IG r‖ ^ 2 ∂μ := by
    have h := hdisc IG hIG IG hIG
    simp_rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ((∫ r, ‖IG r‖ ^ 2 ∂μ : ℝ) : ℂ) = ((∑ q, w q * ‖IG (p q)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      push_cast
      exact h
    exact_mod_cast h'.symm
  -- Real part of the mixed term.
  have hre : ∑ q, w q * RCLike.re ⟪G (p q), IG (p q)⟫_ℂ = ∫ r, ‖IG r‖ ^ 2 ∂μ := by
    have h := congrArg Complex.re hmixed
    rw [Complex.ofReal_re, Complex.re_sum] at h
    rw [← h]
    refine sum_congr rfl fun q _ => ?_
    rw [Complex.re_ofReal_mul, inner_re_symm]
    rfl
  -- Expansion of the square (`eq:SquareExpansion`, `eq:AliasingExpanded`).
  have hnonneg : 0 ≤ ∑ q, w q * ‖G (p q) - IG (p q)‖ ^ 2 :=
    sum_nonneg fun q _ => mul_nonneg (hw q).le (sq_nonneg _)
  have hexp : ∑ q, w q * ‖G (p q) - IG (p q)‖ ^ 2 = ∑ q, w q * ‖G (p q)‖ ^ 2
      - 2 * ∑ q, w q * RCLike.re ⟪G (p q), IG (p q)⟫_ℂ + ∑ q, w q * ‖IG (p q)‖ ^ 2 := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
    ring_nf
  linarith

/-! ### Tangential fields and the far field -/

/-- The dot product `r̂ · v = ∑_i r̂_i v_i` of `r̂ ∈ S²` and `v ∈ ℂ³`. -/
noncomputable def dotR (r : UnitSphere) (v : C3) : ℂ :=
  ∑ i, (((r : R3) i : ℝ) : ℂ) * v i

/-- A field `G : S² → ℂ³` is tangential if `r̂ · G(r̂) = 0` for every `r̂ ∈ S²`
(`eq:tangential`, `eq:ContinuousTangentialField`). -/
def IsTangential (G : UnitSphere → C3) : Prop :=
  ∀ r, dotR r (G r) = 0

/-- `r̂ ∈ S²` as a vector of `ℂ³`. -/
noncomputable def toC3 (r : UnitSphere) : C3 :=
  WithLp.toLp 2 fun i => (((r : R3) i : ℝ) : ℂ)

/-- The tangential projection `P_{r̂} v = (I - r̂ r̂^T) v = v - (r̂^T v) r̂`
(`eq:tangential_projection`). -/
noncomputable def tangentialProjection (r : UnitSphere) (v : C3) : C3 :=
  v - dotR r v • toC3 r

/-- The far field `(𝓕J)(r̂) = c P_{r̂} ∫_{B_a} J(r') e^{-ik⟨r̂, r'⟩} dV'`
(`eq:far_field_operator`). -/
noncomputable def farField (c : ℂ) (k a : ℝ) (J : R3 → C3) (r : UnitSphere) : C3 :=
  c • tangentialProjection r (∫ r' in Metric.ball (0 : R3) a,
    Complex.exp (((-(k * ⟪(r : R3), r'⟫_ℝ) : ℝ) : ℂ) * Complex.I) • J r')

theorem dotR_add (r : UnitSphere) (u v : C3) : dotR r (u + v) = dotR r u + dotR r v := by
  simp only [dotR, PiLp.add_apply, mul_add, sum_add_distrib]

theorem dotR_sub (r : UnitSphere) (u v : C3) : dotR r (u - v) = dotR r u - dotR r v := by
  simp only [dotR, PiLp.sub_apply, mul_sub, sum_sub_distrib]

theorem dotR_smul (r : UnitSphere) (a : ℂ) (u : C3) : dotR r (a • u) = a * dotR r u := by
  simp only [dotR, PiLp.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem dotR_zero (r : UnitSphere) : dotR r 0 = 0 := by
  simp [dotR]

/-- `r̂ · r̂ = |r̂|² = 1`. -/
theorem dotR_toC3 (r : UnitSphere) : dotR r (toC3 r) = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (r : R3)
  rw [norm_eq_of_mem_sphere r, one_pow] at h
  have h' : ∑ i, ((r : R3) i : ℝ) * (r : R3) i = 1 := by
    have hsq : ∀ i, ((r : R3) i : ℝ) * (r : R3) i = (r : R3) i ^ 2 := fun i => (sq _).symm
    simp only [hsq]
    exact h.symm
  simp only [dotR, toC3, PiLp.toLp_apply]
  exact_mod_cast h'

/-- `P_{r̂} v` is orthogonal to `r̂`. -/
theorem dotR_tangentialProjection (r : UnitSphere) (v : C3) :
    dotR r (tangentialProjection r v) = 0 := by
  rw [tangentialProjection, dotR_sub, dotR_smul, dotR_toC3, mul_one, sub_self]

theorem continuous_dotR {f : UnitSphere → C3} (hf : Continuous f) :
    Continuous fun r => dotR r (f r) := by
  unfold dotR
  refine continuous_finsetSum _ fun i _ => ?_
  refine (Complex.continuous_ofReal.comp ?_).mul ?_
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  · exact (PiLp.continuous_apply 2 _ i).comp hf

theorem continuous_toC3 : Continuous toC3 := by
  unfold toC3
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)

theorem continuous_tangentialProjection {f : UnitSphere → C3} (hf : Continuous f) :
    Continuous fun r => tangentialProjection r (f r) :=
  hf.sub ((continuous_dotR hf).smul continuous_toC3)

/-- **Continuity step** of the proof of `lem:TailPointwise`: the far field of a current
density that is integrable over `B_a` is continuous (dominated convergence) and tangential. -/
theorem farField_continuous_tangential (c : ℂ) (k a : ℝ) (J : R3 → C3)
    (hJ : IntegrableOn J (Metric.ball (0 : R3) a)) :
    Continuous (farField c k a J) ∧ IsTangential (farField c k a J) := by
  refine ⟨?_, fun r => ?_⟩
  · -- The integral depends continuously on `r̂` by dominated convergence.
    have hint : Continuous fun r : UnitSphere => ∫ r' in Metric.ball (0 : R3) a,
        Complex.exp (((-(k * ⟪(r : R3), r'⟫_ℝ) : ℝ) : ℂ) * Complex.I) • J r' := by
      refine continuous_of_dominated (bound := fun r' => ‖J r'‖) (fun r => ?_)
        (fun r => ae_of_all _ fun r' => ?_) hJ.norm (ae_of_all _ fun r' => ?_)
      · have hc : Continuous fun r' : R3 =>
            Complex.exp (((-(k * ⟪(r : R3), r'⟫_ℝ) : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact hc.aestronglyMeasurable.smul hJ.aestronglyMeasurable
      · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      · fun_prop
    exact (continuous_tangentialProjection hint).const_smul c
  · rw [farField, dotR_smul, dotR_tangentialProjection, mul_zero]

/-- Every element of `V_L` is tangential if the `Φ_{ℓm}`, `Ψ_{ℓm}` are tangential. -/
theorem tangential_of_mem_bandLimited (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3)
    (hΦ : ∀ ℓ m, IsTangential (Φ ℓ m)) (hΨ : ∀ ℓ m, IsTangential (Ψ ℓ m))
    {F : UnitSphere → C3} (hF : F ∈ bandLimited L Φ Ψ) : IsTangential F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨⟨b, ⟨ℓ, m⟩⟩, _⟩, rfl⟩ := hx
    cases b
    · exact hΨ ℓ m
    · exact hΦ ℓ m
  | zero => exact fun r => dotR_zero r
  | add x y _ _ hx hy => exact fun r => by rw [Pi.add_apply, dotR_add, hx r, hy r, add_zero]
  | smul a x _ hx => exact fun r => by rw [Pi.smul_apply, dotR_smul, hx r, mul_zero]

/-! ### The series of the tail -/

section Tail

variable (σTE σTM : ℕ → ℝ) (x y : ℕ → ℤ → ℂ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3)

/-- The terms of degree `ℓ` of the series `eq:TailRepresentation`,
`∑_m [σ^TE_ℓ x_{ℓm} Φ_{ℓm}(r̂) + σ^TM_ℓ y_{ℓm} Ψ_{ℓm}(r̂)]`. -/
noncomputable def tailTerm (ℓ : ℕ) (r : UnitSphere) : C3 :=
  ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
    (((σTE ℓ : ℂ) * x ℓ m) • Φ ℓ m r + ((σTM ℓ : ℂ) * y ℓ m) • Ψ ℓ m r)

/-- The sum of the moduli of the terms of degree `ℓ` of the series `eq:TailRepresentation`. -/
noncomputable def tailTermNorm (ℓ : ℕ) (r : UnitSphere) : ℝ :=
  ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
    (‖((σTE ℓ : ℂ) * x ℓ m) • Φ ℓ m r‖ + ‖((σTM ℓ : ℂ) * y ℓ m) • Ψ ℓ m r‖)

/-- The partial sum of the series `eq:TailRepresentation` over the degrees `L+1, …, L+n`. -/
noncomputable def tailPartialSum (L n : ℕ) (r : UnitSphere) : C3 :=
  ∑ k ∈ range n, tailTerm σTE σTM x y Φ Ψ (k + L + 1) r

/-- The real tail `∑_{ℓ > L} (2ℓ+1) ((σ^TE_ℓ)² + (σ^TM_ℓ)²)` of `eq:SL`. -/
noncomputable def realTail (L : ℕ) : ℝ :=
  ∑' k : ℕ, farFieldTailTerm σTE σTM (k + L + 1)

theorem norm_tailTerm_le (ℓ : ℕ) (r : UnitSphere) :
    ‖tailTerm σTE σTM x y Φ Ψ ℓ r‖ ≤ tailTermNorm σTE σTM x y Φ Ψ ℓ r :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_add_le _ _)

theorem tailTermNorm_nonneg (ℓ : ℕ) (r : UnitSphere) :
    0 ≤ tailTermNorm σTE σTM x y Φ Ψ ℓ r :=
  sum_nonneg fun _ _ => by positivity

/-- The Cauchy–Schwarz inequality for a double sum of two pairs of products. -/
theorem sq_sum_sum_le {ι κ : Type*} (s : Finset ι) (t : ι → Finset κ) (A B C D : ι → κ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t i, (A i j * B i j + C i j * D i j)) ^ 2 ≤
      (∑ i ∈ s, ∑ j ∈ t i, (A i j ^ 2 + C i j ^ 2)) *
        (∑ i ∈ s, ∑ j ∈ t i, (B i j ^ 2 + D i j ^ 2)) := by
  have key := Finset.sum_mul_sq_le_sq_mul_sq ((s.sigma t) ×ˢ (univ : Finset Bool))
    (fun z => if z.2 then A z.1.1 z.1.2 else C z.1.1 z.1.2)
    (fun z => if z.2 then B z.1.1 z.1.2 else D z.1.1 z.1.2)
  simpa only [Finset.sum_product, Finset.sum_sigma, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false] using key

/-- **Sums over the orders** (second step of `eq:PointwiseSeriesTail`), by `eq:SincKernelDiagonal`. -/
theorem orderSum (hΦd : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Φ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    (hΨd : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Ψ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (r : UnitSphere) :
    ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ((σTE ℓ * ‖Φ ℓ m r‖) ^ 2 + (σTM ℓ * ‖Ψ ℓ m r‖) ^ 2) =
      farFieldTailTerm σTE σTM ℓ / (4 * Real.pi) := by
  simp_rw [mul_pow, sum_add_distrib, ← mul_sum, hΦd ℓ hℓ r, hΨd ℓ hℓ r, farFieldTailTerm]
  ring

/-- **The Cauchy–Schwarz bound** `eq:PointwiseSeriesTail`: for every `L'` and `n`,
`∑_{L' < ℓ ≤ L'+n, m} [|x_{ℓm}| σ^TE_ℓ |Φ_{ℓm}(r̂)| + |y_{ℓm}| σ^TM_ℓ |Ψ_{ℓm}(r̂)|]
  ≤ (∑_{ℓ > L'} (2ℓ+1)/(4π) ((σ^TE_ℓ)² + (σ^TM_ℓ)²))^{1/2}`. -/
theorem partialNorm_le
    (hTE0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σTE ℓ) (hTM0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σTM ℓ)
    (hΦd : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Φ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    (hΨd : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Ψ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    (hBessel : ∀ N : ℕ, ∑ ℓ ∈ Icc 1 N, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (‖x ℓ m‖ ^ 2 + ‖y ℓ m‖ ^ 2) ≤ 1)
    (hsum : Summable (farFieldTailTerm σTE σTM)) (L' n : ℕ) (r : UnitSphere) :
    ∑ k ∈ range n, tailTermNorm σTE σTM x y Φ Ψ (k + L' + 1) r ≤
      Real.sqrt (realTail σTE σTM L' / (4 * Real.pi)) := by
  -- The moduli of the terms are products `|x_{ℓm}| · σ^TE_ℓ |Φ_{ℓm}(r̂)|`.
  have hprod : ∀ k ∈ range n, tailTermNorm σTE σTM x y Φ Ψ (k + L' + 1) r =
      ∑ m ∈ Icc (-((k + L' + 1 : ℕ) : ℤ)) (k + L' + 1 : ℕ),
        (‖x (k + L' + 1) m‖ * (σTE (k + L' + 1) * ‖Φ (k + L' + 1) m r‖) +
          ‖y (k + L' + 1) m‖ * (σTM (k + L' + 1) * ‖Ψ (k + L' + 1) m r‖)) := by
    intro k _
    refine sum_congr rfl fun m _ => ?_
    rw [norm_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hTE0 _ (by omega)), Real.norm_of_nonneg (hTM0 _ (by omega))]
    ring
  rw [sum_congr rfl hprod]
  -- Cauchy–Schwarz.
  have hcs := sq_sum_sum_le (range n) (fun k => Icc (-((k + L' + 1 : ℕ) : ℤ)) (k + L' + 1 : ℕ))
    (fun k m => ‖x (k + L' + 1) m‖) (fun k m => σTE (k + L' + 1) * ‖Φ (k + L' + 1) m r‖)
    (fun k m => ‖y (k + L' + 1) m‖) (fun k m => σTM (k + L' + 1) * ‖Ψ (k + L' + 1) m r‖)
  -- The first factor is at most `1` by the Bessel inequality of `eq:TailRepresentation`.
  have hfirst : ∑ k ∈ range n, ∑ m ∈ Icc (-((k + L' + 1 : ℕ) : ℤ)) (k + L' + 1 : ℕ),
      (‖x (k + L' + 1) m‖ ^ 2 + ‖y (k + L' + 1) m‖ ^ 2) ≤ 1 := by
    set f : ℕ → ℝ := fun ℓ => ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (‖x ℓ m‖ ^ 2 + ‖y ℓ m‖ ^ 2) with hf
    have himg : ∑ k ∈ range n, f (k + L' + 1) = ∑ ℓ ∈ (range n).image (· + L' + 1), f ℓ :=
      (sum_image fun a _ b _ h => by simpa using h).symm
    have hsub : (range n).image (· + L' + 1) ⊆ Icc 1 (L' + n) := by
      intro ℓ hℓ
      simp only [mem_image, mem_range] at hℓ
      obtain ⟨k, hk, rfl⟩ := hℓ
      simp only [mem_Icc]
      omega
    calc _ = ∑ k ∈ range n, f (k + L' + 1) := rfl
      _ = ∑ ℓ ∈ (range n).image (· + L' + 1), f ℓ := himg
      _ ≤ ∑ ℓ ∈ Icc 1 (L' + n), f ℓ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => by positivity
      _ ≤ 1 := hBessel _
  -- The second factor is a partial sum of `S_{L'}² / (4π)` by `eq:SincKernelDiagonal`.
  have hsecond : ∑ k ∈ range n, ∑ m ∈ Icc (-((k + L' + 1 : ℕ) : ℤ)) (k + L' + 1 : ℕ),
      ((σTE (k + L' + 1) * ‖Φ (k + L' + 1) m r‖) ^ 2 +
        (σTM (k + L' + 1) * ‖Ψ (k + L' + 1) m r‖) ^ 2) ≤
      realTail σTE σTM L' / (4 * Real.pi) := by
    rw [sum_congr rfl fun k _ => orderSum σTE σTM Φ Ψ hΦd hΨd (by omega : 1 ≤ k + L' + 1) r,
      ← sum_div]
    gcongr
    have hs : Summable fun k : ℕ => farFieldTailTerm σTE σTM (k + L' + 1) :=
      (summable_nat_add_iff (L' + 1)).mpr hsum
    exact hs.sum_le_tsum _ fun k _ => by
      unfold farFieldTailTerm; positivity
  have hfac0 : 0 ≤ ∑ k ∈ range n, ∑ m ∈ Icc (-((k + L' + 1 : ℕ) : ℤ)) (k + L' + 1 : ℕ),
      ((σTE (k + L' + 1) * ‖Φ (k + L' + 1) m r‖) ^ 2 +
        (σTM (k + L' + 1) * ‖Ψ (k + L' + 1) m r‖) ^ 2) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  calc _ ≤ _ := hcs
    _ ≤ 1 * (realTail σTE σTM L' / (4 * Real.pi)) :=
        mul_le_mul hfirst hsecond hfac0 zero_le_one
    _ = _ := one_mul _

end Tail

/-! ### Lemma `lem:TailPointwise` -/

/-- **Lemma (Pointwise Bound on the Tail)**, `lem:TailPointwise`: with
`F_{>L} = 𝓕J - F_{≤L}`, the field `F_{>L}` is continuous and tangential, the series
`eq:TailRepresentation` converges absolutely at every point and uniformly on `S²` to
`F_{>L}`, and `|F_{>L}(r̂)|² ≤ S_L² / (4π)` for every `r̂ ∈ S²` (`eq:TailPointwise`).

The hypotheses are listed in the header of the file, each with its thesis label. -/
theorem tailPointwise (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3)
    (μ : Measure UnitSphere) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    -- `def:vsh`, `rem:VSHTangential`
    (hΦc : ∀ ℓ m, Continuous (Φ ℓ m)) (hΨc : ∀ ℓ m, Continuous (Ψ ℓ m))
    (hΦt : ∀ ℓ m, IsTangential (Φ ℓ m)) (hΨt : ∀ ℓ m, IsTangential (Ψ ℓ m))
    -- `cor:SincKernelDiagonal` (`eq:SincKernelDiagonal`)
    (hΦd : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Φ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    (hΨd : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ r : UnitSphere,
      ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, ‖Ψ ℓ m r‖ ^ 2 = (2 * ℓ + 1) / (4 * Real.pi))
    -- `thm:FFSingularValues`, `cor:FFSingularValuesGeometric` (for `lem:TailSumFinite`)
    (σTE σTM : ℕ → ℝ) {C q : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1)
    (hTE0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σTE ℓ) (hTM0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σTM ℓ)
    (hTE : ∀ ℓ, 1 ≤ ℓ → σTE ℓ ≤ C * q ^ ℓ) (hTM : ∀ ℓ, 1 ≤ ℓ → σTM ℓ ≤ C * q ^ ℓ)
    -- `def:currents`, `def:far_field_operator`: the current density and its far field
    (c : ℂ) (k a : ℝ) (J : R3 → C3)
    (hJ : MemLp J 2 (volume.restrict (Metric.ball (0 : R3) a)))
    -- `def:FarFieldTail`: the band-limited part `F_{≤L} ∈ V_L`
    (Fle : UnitSphere → C3) (hFle : Fle ∈ bandLimited L Φ Ψ)
    -- `rem:TailExpansion` (`eq:TailRepresentation`)
    (x y : ℕ → ℤ → ℂ)
    (hBessel : ∀ N : ℕ, ∑ ℓ ∈ Icc 1 N, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (‖x ℓ m‖ ^ 2 + ‖y ℓ m‖ ^ 2) ≤ 1)
    (hL2 : Tendsto (fun n => ∫ r, ‖(farField c k a J r - Fle r) -
      tailPartialSum σTE σTM x y Φ Ψ L n r‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    let Ftail := fun r => farField c k a J r - Fle r
    Continuous Ftail ∧ IsTangential Ftail ∧
      (∀ r, Summable fun k => tailTermNorm σTE σTM x y Φ Ψ (k + L + 1) r) ∧
      TendstoUniformly (tailPartialSum σTE σTM x y Φ Ψ L) Ftail atTop ∧
      ∀ r, ENNReal.ofReal (‖Ftail r‖ ^ 2) ≤
        farFieldTailSumSq σTE σTM L / ENNReal.ofReal (4 * Real.pi) := by
  intro Ftail
  have hpi : 0 < 4 * Real.pi := by positivity
  /- Continuity: `𝓕J` is continuous and tangential, and so is `F_{≤L} ∈ V_L`. -/
  have hJint : IntegrableOn J (Metric.ball (0 : R3) a) := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : R3) a)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact hJ.integrable one_le_two
  obtain ⟨hFc, hFt⟩ := farField_continuous_tangential c k a J hJint
  have hFtc : Continuous Ftail :=
    hFc.sub (continuous_of_mem_bandLimited L Φ Ψ hΦc hΨc hFle)
  have hFtt : IsTangential Ftail := fun r => by
    simp only [Ftail]
    rw [dotR_sub, hFt r, tangential_of_mem_bandLimited L Φ Ψ hΦt hΨt hFle r, sub_zero]
  /- `lem:TailSumFinite`: the series `eq:SL` converges, and its remainders tend to zero. -/
  obtain ⟨hfin, -⟩ := tailSumFinite hC hq0 hq1 hTE0 hTM0 hTE hTM
  have hterm0 : ∀ ℓ, 0 ≤ farFieldTailTerm σTE σTM ℓ := fun ℓ => by
    unfold farFieldTailTerm; positivity
  have hsqfin : ∀ L', farFieldTailSumSq σTE σTM L' ≠ ⊤ := by
    intro L' h
    apply hfin L'
    rw [farFieldTailSum, h, ENNReal.top_rpow_of_pos (by norm_num)]
  have hsum : Summable (farFieldTailTerm σTE σTM) := by
    have h := ENNReal.summable_toReal (hsqfin 0)
    simp only [ENNReal.toReal_ofReal (hterm0 _), add_zero] at h
    exact (summable_nat_add_iff 1).mp h
  have hsqeq : ∀ L', farFieldTailSumSq σTE σTM L' = ENNReal.ofReal (realTail σTE σTM L') := by
    intro L'
    rw [← ENNReal.ofReal_toReal (hsqfin L'), farFieldTailSumSq,
      ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (hterm0 _), realTail]
  have htail0 : Tendsto (fun n => realTail σTE σTM (L + n)) atTop (𝓝 0) := by
    have h := (tendsto_sum_nat_add (farFieldTailTerm σTE σTM)).comp
      (tendsto_add_atTop_nat (L + 1))
    refine h.congr fun n => ?_
    simp only [Function.comp, realTail]
    exact tsum_congr fun k => by congr 1; omega
  -- The bound `e_n = (S_{L+n}² / (4π))^{1/2}` of `eq:PointwiseSeriesTail` tends to zero.
  set e : ℕ → ℝ := fun n => Real.sqrt (realTail σTE σTM (L + n) / (4 * Real.pi)) with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have h1 := htail0.div_const (4 * Real.pi)
    rw [zero_div] at h1
    have h := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h
    exact h
  /- Absolute convergence (`eq:PointwiseSeriesTail` with `L' = L`). -/
  have hpart := partialNorm_le σTE σTM x y Φ Ψ hTE0 hTM0 hΦd hΨd hBessel hsum
  have habs : ∀ (L' : ℕ) (r : UnitSphere),
      Summable fun k => tailTermNorm σTE σTM x y Φ Ψ (k + L' + 1) r := fun L' r =>
    summable_of_sum_range_le (fun _ => tailTermNorm_nonneg _ _ _ _ _ _ _ _) (hpart L' · r)
  have hsumv : ∀ (L' : ℕ) (r : UnitSphere),
      Summable fun k => tailTerm σTE σTM x y Φ Ψ (k + L' + 1) r := fun L' r =>
    (habs L' r).of_norm_bounded fun _ => norm_tailTerm_le _ _ _ _ _ _ _ _
  -- The sum of the series at `r̂` and the bound of its remainders.
  set g : UnitSphere → C3 := fun r => ∑' k, tailTerm σTE σTM x y Φ Ψ (k + L + 1) r with hg
  have hnorm_tsum : ∀ (L' : ℕ) (r : UnitSphere),
      ‖∑' k, tailTerm σTE σTM x y Φ Ψ (k + L' + 1) r‖ ≤
        Real.sqrt (realTail σTE σTM L' / (4 * Real.pi)) := by
    intro L' r
    have hn : Summable fun k => ‖tailTerm σTE σTM x y Φ Ψ (k + L' + 1) r‖ :=
      (habs L' r).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun _ => norm_tailTerm_le _ _ _ _ _ _ _ _
    refine (norm_tsum_le_tsum_norm hn).trans ?_
    refine (hn.tsum_le_tsum (fun _ => norm_tailTerm_le _ _ _ _ _ _ _ _) (habs L' r)).trans ?_
    exact Real.tsum_le_of_sum_range_le (fun _ => tailTermNorm_nonneg _ _ _ _ _ _ _ _)
      (hpart L' · r)
  have hrem : ∀ n r, ‖g r - tailPartialSum σTE σTM x y Φ Ψ L n r‖ ≤ e n := by
    intro n r
    have h := (hsumv L r).sum_add_tsum_nat_add n
    have hg' : g r - tailPartialSum σTE σTM x y Φ Ψ L n r =
        ∑' k, tailTerm σTE σTM x y Φ Ψ (k + (L + n) + 1) r := by
      rw [show g r = ∑' k, tailTerm σTE σTM x y Φ Ψ (k + L + 1) r from rfl, ← h,
        tailPartialSum, add_sub_cancel_left]
      exact tsum_congr fun k => by congr 1; omega
    rw [hg']
    exact hnorm_tsum (L + n) r
  /- Uniform convergence. -/
  have hunif : TendstoUniformly (tailPartialSum σTE σTM x y Φ Ψ L) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [he0.eventually (gt_mem_nhds hε)] with n hn r
    rw [dist_eq_norm]
    exact (hrem n r).trans_lt hn
  have hPc : ∀ n, Continuous (tailPartialSum σTE σTM x y Φ Ψ L n) := fun n => by
    unfold tailPartialSum tailTerm
    refine continuous_finsetSum _ fun ℓ _ => continuous_finsetSum _ fun m _ => ?_
    have h1 := hΦc (ℓ + L + 1) m
    have h2 := hΨc (ℓ + L + 1) m
    fun_prop
  have hgc : Continuous g := hunif.continuous (Frequently.of_forall hPc)
  /- Identification of the sum with `F_{>L}`: both are continuous and coincide in the
  far-field space. -/
  have hid : Ftail = g := by
    set h : UnitSphere → ℝ := fun r => ‖Ftail r - g r‖ ^ 2 with hh
    have hhc : Continuous h := by fun_prop
    have hint : ∀ n, ∫ r, h r ∂μ ≤
        2 * ∫ r, ‖Ftail r - tailPartialSum σTE σTM x y Φ Ψ L n r‖ ^ 2 ∂μ +
          2 * e n ^ 2 * μ.real Set.univ := by
      intro n
      have hPn := hPc n
      have hb : ∀ r, h r ≤ 2 * ‖Ftail r - tailPartialSum σTE σTM x y Φ Ψ L n r‖ ^ 2 +
          2 * e n ^ 2 := by
        intro r
        have h1 := norm_sub_le_norm_sub_add_norm_sub (Ftail r)
          (tailPartialSum σTE σTM x y Φ Ψ L n r) (g r)
        have h2 : ‖tailPartialSum σTE σTM x y Φ Ψ L n r - g r‖ ≤ e n := by
          rw [norm_sub_rev]; exact hrem n r
        have h3 := norm_nonneg (Ftail r - tailPartialSum σTE σTM x y Φ Ψ L n r)
        have h4 := norm_nonneg (tailPartialSum σTE σTM x y Φ Ψ L n r - g r)
        have h5 := norm_nonneg (Ftail r - g r)
        have h6 := pow_le_pow_left₀ h5 h1 2
        have h7 := pow_le_pow_left₀ h4 h2 2
        simp only [hh]
        nlinarith [sq_nonneg (‖Ftail r - tailPartialSum σTE σTM x y Φ Ψ L n r‖ -
          ‖tailPartialSum σTE σTM x y Φ Ψ L n r - g r‖)]
      calc ∫ r, h r ∂μ
          ≤ ∫ r, (2 * ‖Ftail r - tailPartialSum σTE σTM x y Φ Ψ L n r‖ ^ 2 + 2 * e n ^ 2) ∂μ :=
            integral_mono (integrable_of_continuous μ hhc)
              (integrable_of_continuous μ (by fun_prop)) hb
        _ = _ := by
            rw [integral_add (integrable_of_continuous μ (by fun_prop)) (integrable_const _),
              integral_const_mul, integral_const, smul_eq_mul]
            ring
    have hlim : Tendsto (fun n => 2 * ∫ r, ‖Ftail r - tailPartialSum σTE σTM x y Φ Ψ L n r‖ ^ 2 ∂μ +
        2 * e n ^ 2 * μ.real Set.univ) atTop (𝓝 0) := by
      have := ((hL2.const_mul 2).add (((he0.pow 2).const_mul 2).mul_const (μ.real Set.univ)))
      simpa using this
    have hle : ∫ r, h r ∂μ ≤ 0 := ge_of_tendsto' hlim hint
    have h0 : ∫ r, h r ∂μ = 0 :=
      le_antisymm hle (integral_nonneg fun r => by simp only [hh]; positivity)
    have hae := (integral_eq_zero_iff_of_nonneg (fun r => by simp only [hh, Pi.zero_apply]; positivity)
      (integrable_of_continuous μ hhc)).mp h0
    have hz : h = 0 := (Continuous.ae_eq_iff_eq μ hhc continuous_const).mp hae
    funext r
    have := congrFun hz r
    simp only [hh, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    exact this
  refine ⟨hFtc, hFtt, habs L, hid ▸ hunif, fun r => ?_⟩
  /- Pointwise bound (`eq:PointwiseTailBound`). -/
  have hb := hnorm_tsum L r
  have hval : Ftail r = ∑' k, tailTerm σTE σTM x y Φ Ψ (k + L + 1) r := congrFun hid r
  rw [← hval] at hb
  have hT0 : 0 ≤ realTail σTE σTM L / (4 * Real.pi) :=
    div_nonneg (tsum_nonneg fun _ => hterm0 _) hpi.le
  have hsq : ‖Ftail r‖ ^ 2 ≤ realTail σTE σTM L / (4 * Real.pi) := by
    calc ‖Ftail r‖ ^ 2 ≤ Real.sqrt (realTail σTE σTM L / (4 * Real.pi)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = _ := Real.sq_sqrt hT0
  rw [hsqeq L, ← ENNReal.ofReal_div_of_pos hpi]
  exact ENNReal.ofReal_le_ofReal hsq

end InterpolationBounds

end Thesis
