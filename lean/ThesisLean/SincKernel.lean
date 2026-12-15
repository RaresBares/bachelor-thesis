/-
Lemma (Basis and Expansion of the Band-Limited Far Fields), proofs/20_SincKernel.tex,
label `lem:BandLimitedBasis`.

Let `L ∈ ℕ`, and let `V_L` be the space of band-limited far fields with band limit `L`
(`def:BandLimited`),
  `V_L = span{Φ_{ℓm}, Ψ_{ℓm} : 1 ≤ ℓ ≤ L, |m| ≤ ℓ}`                       (`eq:BandLimited`),
with the coefficients `a_{ℓm} = ⟨F, Φ_{ℓm}⟩_𝓕`, `b_{ℓm} = ⟨F, Ψ_{ℓm}⟩_𝓕` (`eq:VSHCoefficients`).
Then a far field `F ∈ 𝓕` lies in `V_L` if and only if its coefficients `a_{ℓm}` and `b_{ℓm}`
vanish for every degree `ℓ ≥ L+1`.  The normalized vector spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}`
with `ℓ ∈ {1, …, L}` and `m ∈ {-ℓ, …, ℓ}` form an orthonormal basis of `V_L` with `2(L(L+2))`
elements, and every `F ∈ V_L` has the expansion
  `F = ∑_{ℓ=1}^{L} ∑_{m=-ℓ}^{ℓ} [a_{ℓm} Φ_{ℓm} + b_{ℓm} Ψ_{ℓm}]`,
  `a_{ℓm} = ∫_{S²} Φ_{ℓm}(ŝ)^H F(ŝ) dΩ(ŝ)`,  `b_{ℓm} = ∫_{S²} Ψ_{ℓm}(ŝ)^H F(ŝ) dΩ(ŝ)`
                                                               (`eq:BandLimitedCoefficients`).

Lemma (Properties of the Vector Sinc Kernel), proofs/20_SincKernel.tex,
label `lem:SincKernelProperties`.

Let `L ∈ ℕ`, and let `K_L` be the vector sinc kernel (`def:SincKernel`),
  `K_L(r̂, ŝ) = ∑_{ℓ=1}^{L} ∑_{m=-ℓ}^{ℓ} [Φ_{ℓm}(r̂) Φ_{ℓm}(ŝ)^H + Ψ_{ℓm}(r̂) Ψ_{ℓm}(ŝ)^H]`.
For every `ŝ ∈ S²`, every column of `K_L(r̂, ŝ)`, as a function of `r̂ ∈ S²`, is an element of
`V_L`.  Moreover, for all `r̂, ŝ ∈ S²`,
  `K_L(r̂, ŝ)^H = K_L(ŝ, r̂)`,  `r̂^T K_L(r̂, ŝ) = 0^T`,  `K_L(r̂, ŝ) ŝ = 0`
                                                               (`eq:SincKernelProperties`).

Lemma (Reproducing Property), proofs/20_SincKernel.tex, label `lem:SincKernelReproducing`.

Let `L ∈ ℕ`.  For every `F ∈ 𝓕`, the integral `∫_{S²} K_L(r̂, ŝ) F(ŝ) dΩ(ŝ)`
(`eq:SincKernelIntegral`) is, as a function of `r̂ ∈ S²`, the orthogonal projection of `F` onto
`V_L`.  In particular, for every `F ∈ V_L` and every `r̂ ∈ S²`,
  `F(r̂) = ∫_{S²} K_L(r̂, ŝ) F(ŝ) dΩ(ŝ)`                         (`eq:SincKernelReproducing`).

Modelling.
* `S²` is `SphereSampling.UnitSphere`, `ℂ³` is `EuclideanSpace ℂ (Fin 3)`.  The surface measure
  `dΩ` is an arbitrary measure `μ` on `S²` (no property of `dΩ` is used).  `L²(S²; ℂ³)` is
  Mathlib's `Lp ℂ³ 2 μ`, whose elements are classes of functions equal `μ`-almost everywhere;
  `F(ŝ)` for `F ∈ L²(S²; ℂ³)` is a representative of the class.
* The inner product `eq:ip_far_fields`, `⟨F₁, F₂⟩_𝓕 = ∫ F₁ · F₂^* dΩ`, is linear in the first
  argument; Mathlib's inner product is linear in the second, so `⟨F₁, F₂⟩_𝓕 = ⟪F₂, F₁⟫`
  (`ffInner`, with `ffInner_eq_integral` for the integral form).
* The far-field space `𝓕` (`def:far_field_space`) is the subspace `farFieldSpace μ` of the
  tangential elements of `L²(S²; ℂ³)`, `r̂ · F(r̂) = ∑_i r̂_i F_i(r̂) = 0` (`eq:tangential`,
  `InterpolationBounds.dotR`).  Since an element of `L²` is a class of functions, the condition
  holds for almost every `r̂` (the thesis writes "for every `r̂`").
* The normalized vector spherical harmonics `Φ_{ℓm}`, `Ψ_{ℓm}` are arbitrary functions
  `Φ Ψ : ℕ → ℤ → S² → ℂ³` (pointwise values, `def:vsh`).  Their classes in `L²(S²; ℂ³)` are
  `toL2 μ (Φ ℓ m)`, `toL2 μ (Ψ ℓ m)`.  The pairs `(ℓ, m)` with `ℓ ≥ 1`, `|m| ≤ ℓ` are
  `vshValid`; the pairs with `1 ≤ ℓ ≤ L` are `SphereSampling.vshIndex L`.
* `V_L` appears in the two forms of `def:BandLimited`: as the span `bandLimitedL2 μ L Φ Ψ` of the
  classes in `L²(S²; ℂ³)` (for the equivalence, the orthonormal basis, the dimension and the
  orthogonal projection), and, by the identification at the end of `def:BandLimited` ("every
  element of `V_L` is identified with its finite linear combination of normalized vector
  spherical harmonics, so that its value at every point of `S²` is defined"), as the span
  `SphereSampling.bandLimited L Φ Ψ` of the functions themselves (for the pointwise statements).
  Every element of the latter is square integrable and its class lies in the former
  (`memLp_toL2_mem_of_mem_bandLimited`).
* The vector sinc kernel is `SphereSampling.sincKernel` (first line of `eq:SincKernel`), a
  `3 × 3` matrix, and `K_L(r̂, ŝ) v` is `InterpolationBounds.kernelApply`.  The `j`-th column of
  `K_L(r̂, ŝ)` is `kernelColumn L Φ Ψ r̂ ŝ j`.  A real vector `r̂` as a vector of `ℂ³` is
  `InterpolationBounds.toC3`; `r̂^T K` is `Matrix.vecMul`, `K ŝ` is `Matrix.mulVec`.
* The orthogonal projection onto `V_L` is Mathlib's `Submodule.starProjection`.

Assumptions (results of the thesis that the proofs cite and that are not formalized in Lean).
* `rem:VSHBasis` (Colton and Kress), bundled as `VSHBasisFact μ Φ Ψ`: the normalized vector
  spherical harmonics with `ℓ ≥ 1`, `|m| ≤ ℓ` are elements of `L²(S²; ℂ³)` and satisfy the
  orthonormality relations `eq:VSHBasisFact`,
    `⟨Φ_{ℓm}, Φ_{ℓ'm'}⟩_𝓕 = ⟨Ψ_{ℓm}, Ψ_{ℓ'm'}⟩_𝓕 = δ_{ℓℓ'} δ_{mm'}`,  `⟨Φ_{ℓm}, Ψ_{ℓ'm'}⟩_𝓕 = 0`.
  For `lem:SincKernelProperties` only the square integrability is assumed.
* `rem:VSHBasis`, density (only for `lem:BandLimitedBasis`, the "if" direction of the
  equivalence): the closure of the span of all `Φ_{ℓm}`, `Ψ_{ℓm}` (`ℓ ≥ 1`, `|m| ≤ ℓ`) in
  `L²(S²; ℂ³)` is the far-field space `𝓕`, i.e. their linear combinations lie in `𝓕` and are
  dense in `𝓕`.
* `rem:VSHTangential` (only for `lem:SincKernelProperties`): `r̂ · Φ_{ℓm}(r̂) = r̂ · Ψ_{ℓm}(r̂) = 0`
  for every `r̂ ∈ S²`.

Everything else is proved: the orthonormality of the family indexed by `(Φ/Ψ, ℓ, m)`, the
orthonormal basis of `V_L` and its dimension `2(L(L+2))` (`eq:BandLimitedDim`, with the counting
of `ThesisLean.DegreeSum`), both directions of the equivalence, the expansion and the integral form
of the coefficients, the columns of the kernel, its Hermitian symmetry and tangentiality, the
integrability of the integrand, the exchange of the finite sums with the integral
(`eq:SincKernelTerm`, `eq:SincKernelProjection`), the identification with the orthogonal
projection, and the reproducing identity at every point.

Deviation: the reproducing lemma is proved for every `F ∈ L²(S²; ℂ³)`, not only for `F ∈ 𝓕`
(the tangentiality of `F` is not used by the thesis proof).
-/
import ThesisLean.InterpolationBounds

open Finset MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix

namespace Thesis

namespace SincKernel

open SphereSampling InterpolationBounds

/-- The space `ℂ³`. -/
local notation "C3" => EuclideanSpace ℂ (Fin 3)

/-- The space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Square-integrable functions on `S²` -/

section L2

variable (μ : Measure UnitSphere)

open Classical in
/-- The class in `L²(S²; ℂ³)` of a square-integrable function (and `0` otherwise). -/
noncomputable def toL2 (f : UnitSphere → C3) : Lp C3 2 μ :=
  if h : MemLp f 2 μ then h.toLp f else 0

variable {μ}

theorem toL2_of_memLp {f : UnitSphere → C3} (hf : MemLp f 2 μ) : toL2 μ f = hf.toLp f := by
  unfold toL2
  split_ifs with h
  · rfl
  · exact absurd hf h

theorem toL2_ae {f : UnitSphere → C3} (hf : MemLp f 2 μ) : ⇑(toL2 μ f) =ᵐ[μ] f := by
  rw [toL2_of_memLp hf]
  exact hf.coeFn_toLp

theorem toL2_add {f g : UnitSphere → C3} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toL2 μ (f + g) = toL2 μ f + toL2 μ g := by
  rw [toL2_of_memLp hf, toL2_of_memLp hg, toL2_of_memLp (hf.add hg)]
  exact MemLp.toLp_add hf hg

theorem toL2_smul (c : ℂ) {f : UnitSphere → C3} (hf : MemLp f 2 μ) :
    toL2 μ (c • f) = c • toL2 μ f := by
  rw [toL2_of_memLp hf, toL2_of_memLp (hf.const_smul c)]
  exact MemLp.toLp_const_smul c hf

theorem toL2_zero : toL2 μ (0 : UnitSphere → C3) = 0 := by
  rw [toL2_of_memLp MemLp.zero]
  exact MemLp.toLp_zero _

/-- The class of `F ∈ L²` is `F`. -/
theorem toL2_coeFn (F : Lp C3 2 μ) : toL2 μ (⇑F) = F := by
  rw [toL2_of_memLp (Lp.memLp F)]
  exact Lp.toLp_coeFn F _

/-- A finite sum of square-integrable functions is square integrable, and its class is the sum
of the classes. -/
theorem toL2_sum {ι : Type*} (s : Finset ι) (f : ι → UnitSphere → C3)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ ∧ toL2 μ (∑ i ∈ s, f i) = ∑ i ∈ s, toL2 μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [toL2_zero]⟩
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hfa := hf a (mem_insert_self a s)
    obtain ⟨hs, hs'⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    exact ⟨hfa.add hs, by rw [toL2_add hfa hs, hs']⟩

/-- The product `f^H g` of two square-integrable functions is integrable. -/
theorem integrable_inner_of_memLp {f g : UnitSphere → C3} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun s => ⟪f s, g s⟫_ℂ) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (toL2 μ f) (toL2 μ g)).congr ?_
  filter_upwards [toL2_ae hf, toL2_ae hg] with s h1 h2
  rw [h1, h2]

/-- `∫ f^H g dΩ` is the `L²` inner product of the classes. -/
theorem integral_inner_of_memLp {f g : UnitSphere → C3} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : ∫ s, ⟪f s, g s⟫_ℂ ∂μ = ⟪toL2 μ f, toL2 μ g⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae hf, toL2_ae hg] with s h1 h2
  rw [h1, h2]

end L2

/-! ### The far-field space and the coefficients -/

section FarField

variable {μ : Measure UnitSphere}

/-- The inner product of the far-field space (`eq:ip_far_fields`), `⟨F₁, F₂⟩_𝓕`, linear in the
first argument. -/
noncomputable def ffInner (F G : Lp C3 2 μ) : ℂ := ⟪G, F⟫_ℂ

/-- `⟨F₁, F₂⟩_𝓕 = ∫_{S²} F₁ · F₂^* dΩ` (`eq:ip_far_fields`). -/
theorem ffInner_eq_integral (F G : Lp C3 2 μ) :
    ffInner F G = ∫ r, ∑ i, F r i * conj (G r i) ∂μ := by
  rw [ffInner, L2.inner_def]
  rfl

variable (μ) in
/-- The far-field space `𝓕 = L²_t(S²; ℂ³)` (`def:far_field_space`): the tangential elements of
`L²(S²; ℂ³)`, `r̂ · F(r̂) = 0` (`eq:tangential`) for almost every `r̂`. -/
def farFieldSpace : Submodule ℂ (Lp C3 2 μ) where
  carrier := {F | ∀ᵐ r ∂μ, dotR r (F r) = 0}
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG, Lp.coeFn_add F G] with r h1 h2 h3
    rw [h3, Pi.add_apply, dotR_add, h1, h2, add_zero]
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (E := C3) (p := 2) (μ := μ)] with r h
    rw [h, Pi.zero_apply, dotR_zero]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF, Lp.coeFn_smul c F] with r h1 h2
    rw [h2, Pi.smul_apply, dotR_smul, h1, mul_zero]

/-- The coefficient `a_{ℓm} = ⟨F, Φ_{ℓm}⟩_𝓕` (`eq:VSHCoefficients`). -/
noncomputable def coeffA (Φ : ℕ → ℤ → UnitSphere → C3) (F : Lp C3 2 μ) (ℓ : ℕ) (m : ℤ) : ℂ :=
  ffInner F (toL2 μ (Φ ℓ m))

/-- The coefficient `b_{ℓm} = ⟨F, Ψ_{ℓm}⟩_𝓕` (`eq:VSHCoefficients`). -/
noncomputable def coeffB (Ψ : ℕ → ℤ → UnitSphere → C3) (F : Lp C3 2 μ) (ℓ : ℕ) (m : ℤ) : ℂ :=
  ffInner F (toL2 μ (Ψ ℓ m))

end FarField

/-! ### Indices and the hypotheses of `rem:VSHBasis` -/

/-- The indices `(Φ/Ψ, ℓ, m)` of all normalized vector spherical harmonics: `ℓ ≥ 1`, `|m| ≤ ℓ`. -/
def vshValid : Set (Bool × (Σ _ : ℕ, ℤ)) := {x | 1 ≤ x.2.1 ∧ |x.2.2| ≤ (x.2.1 : ℤ)}

theorem mem_vshValid {b : Bool} {ℓ : ℕ} {m : ℤ} :
    ((b, ⟨ℓ, m⟩) : Bool × (Σ _ : ℕ, ℤ)) ∈ vshValid ↔ 1 ≤ ℓ ∧ |m| ≤ (ℓ : ℤ) := Iff.rfl

theorem mem_vshIndex_iff {L : ℕ} {b : Bool} {ℓ : ℕ} {m : ℤ} :
    ((b, ⟨ℓ, m⟩) : Bool × (Σ _ : ℕ, ℤ)) ∈ vshIndex L ↔ (1 ≤ ℓ ∧ ℓ ≤ L) ∧ |m| ≤ (ℓ : ℤ) := by
  simp only [vshIndex, mem_product, mem_univ, true_and]
  exact mem_degreePairs L ℓ m

theorem mem_vshValid_of_mem_vshIndex {L : ℕ} {x : Bool × (Σ _ : ℕ, ℤ)}
    (hx : x ∈ vshIndex L) : x ∈ vshValid := by
  obtain ⟨b, ℓ, m⟩ := x
  rw [mem_vshIndex_iff] at hx
  exact ⟨hx.1.1, hx.2⟩

theorem le_of_mem_vshIndex {L : ℕ} {x : Bool × (Σ _ : ℕ, ℤ)} (hx : x ∈ vshIndex L) :
    x.2.1 ≤ L := by
  obtain ⟨b, ℓ, m⟩ := x
  rw [mem_vshIndex_iff] at hx
  exact hx.1.2

/-- Index pairs of the double sums `∑_{ℓ=1}^{L} ∑_{m=-ℓ}^{ℓ}` satisfy `ℓ ≥ 1` and `|m| ≤ ℓ`. -/
theorem valid_of_mem {L ℓ : ℕ} {m : ℤ} (hℓ : ℓ ∈ Icc 1 L) (hm : m ∈ Icc (-(ℓ : ℤ)) ℓ) :
    1 ≤ ℓ ∧ |m| ≤ (ℓ : ℤ) :=
  ⟨(mem_Icc.mp hℓ).1, abs_le.mpr (mem_Icc.mp hm)⟩

/-- The sum over the index set of `V_L` as the double sum over the degrees and the orders. -/
theorem sum_vshIndex {M : Type*} [AddCommMonoid M] (L : ℕ) (g : Bool × (Σ _ : ℕ, ℤ) → M) :
    ∑ x : vshIndex L, g x.1 = ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (g (true, ⟨ℓ, m⟩) + g (false, ⟨ℓ, m⟩)) := by
  rw [Finset.sum_coe_sort (vshIndex L) g, vshIndex, sum_product, Fintype.sum_bool, degreePairs,
    sum_sigma, sum_sigma, ← sum_add_distrib]
  refine sum_congr rfl fun ℓ _ => ?_
  rw [← sum_add_distrib]

variable (μ : Measure UnitSphere) in
/-- The class in `L²(S²; ℂ³)` of the function `Φ_{ℓm}` (tag `true`) or `Ψ_{ℓm}` (tag `false`). -/
noncomputable def vshL2 (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (x : Bool × (Σ _ : ℕ, ℤ)) :
    Lp C3 2 μ :=
  toL2 μ (vshFamily Φ Ψ x)

/-- `rem:VSHBasis` (Colton and Kress), orthonormality `eq:VSHBasisFact`: the normalized vector
spherical harmonics with `ℓ ≥ 1`, `|m| ≤ ℓ` are square integrable on `S²` and orthonormal in the
far-field space. -/
structure VSHBasisFact (μ : Measure UnitSphere) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) : Prop where
  memLp_Φ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Φ ℓ m) 2 μ
  memLp_Ψ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Ψ ℓ m) 2 μ
  inner_ΦΦ : ∀ (ℓ : ℕ) (m : ℤ) (ℓ' : ℕ) (m' : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → 1 ≤ ℓ' →
    |m'| ≤ (ℓ' : ℤ) →
    ffInner (toL2 μ (Φ ℓ m)) (toL2 μ (Φ ℓ' m')) = if ℓ = ℓ' ∧ m = m' then 1 else 0
  inner_ΨΨ : ∀ (ℓ : ℕ) (m : ℤ) (ℓ' : ℕ) (m' : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → 1 ≤ ℓ' →
    |m'| ≤ (ℓ' : ℤ) →
    ffInner (toL2 μ (Ψ ℓ m)) (toL2 μ (Ψ ℓ' m')) = if ℓ = ℓ' ∧ m = m' then 1 else 0
  inner_ΦΨ : ∀ (ℓ : ℕ) (m : ℤ) (ℓ' : ℕ) (m' : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → 1 ≤ ℓ' →
    |m'| ≤ (ℓ' : ℤ) → ffInner (toL2 μ (Φ ℓ m)) (toL2 μ (Ψ ℓ' m')) = 0

section Basis

variable {μ : Measure UnitSphere} {Φ Ψ : ℕ → ℤ → UnitSphere → C3}

theorem memLp_vshFamily
    (hΦ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Φ ℓ m) 2 μ)
    (hΨ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Ψ ℓ m) 2 μ)
    {x : Bool × (Σ _ : ℕ, ℤ)} (hx : x ∈ vshValid) : MemLp (vshFamily Φ Ψ x) 2 μ := by
  obtain ⟨b, ℓ, m⟩ := x
  rw [mem_vshValid] at hx
  cases b
  · exact hΨ ℓ m hx.1 hx.2
  · exact hΦ ℓ m hx.1 hx.2

theorem VSHBasisFact.memLp (h : VSHBasisFact μ Φ Ψ) {x : Bool × (Σ _ : ℕ, ℤ)}
    (hx : x ∈ vshValid) : MemLp (vshFamily Φ Ψ x) 2 μ :=
  memLp_vshFamily h.memLp_Φ h.memLp_Ψ hx

/-- The normalized vector spherical harmonics are an orthonormal family in `L²(S²; ℂ³)`
(`eq:VSHBasisFact`). -/
theorem VSHBasisFact.orthonormal (h : VSHBasisFact μ Φ Ψ) :
    Orthonormal ℂ (fun x : vshValid => vshL2 μ Φ Ψ x.1) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨⟨b, ℓ, m⟩, hx⟩ ⟨⟨b', ℓ', m'⟩, hy⟩
  have hx' := mem_vshValid.mp hx
  have hy' := mem_vshValid.mp hy
  have hiff : ((⟨(b, ⟨ℓ, m⟩), hx⟩ : vshValid) = ⟨(b', ⟨ℓ', m'⟩), hy⟩) ↔
      (b = b' ∧ ℓ = ℓ' ∧ m = m') := by
    constructor
    · intro he
      have he' := congrArg Subtype.val he
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at he'
      obtain ⟨h1, h2, h3⟩ := he'
      exact ⟨h1, h2, eq_of_heq h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  rw [if_congr hiff rfl rfl]
  cases b <;> cases b'
  · -- `Ψ`, `Ψ`
    change ffInner (toL2 μ (Ψ ℓ' m')) (toL2 μ (Ψ ℓ m)) = _
    rw [h.inner_ΨΨ ℓ' m' ℓ m hy'.1 hy'.2 hx'.1 hx'.2]
    exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨rfl, h1.symm, h2.symm⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩ rfl rfl
  · -- `Ψ`, `Φ`
    change ffInner (toL2 μ (Φ ℓ' m')) (toL2 μ (Ψ ℓ m)) = _
    rw [h.inner_ΦΨ ℓ' m' ℓ m hy'.1 hy'.2 hx'.1 hx'.2]
    simp
  · -- `Φ`, `Ψ`
    change ⟪toL2 μ (Φ ℓ m), toL2 μ (Ψ ℓ' m')⟫_ℂ = _
    rw [← inner_conj_symm]
    change conj (ffInner (toL2 μ (Φ ℓ m)) (toL2 μ (Ψ ℓ' m'))) = _
    rw [h.inner_ΦΨ ℓ m ℓ' m' hx'.1 hx'.2 hy'.1 hy'.2]
    simp
  · -- `Φ`, `Φ`
    change ffInner (toL2 μ (Φ ℓ' m')) (toL2 μ (Φ ℓ m)) = _
    rw [h.inner_ΦΦ ℓ' m' ℓ m hy'.1 hy'.2 hx'.1 hx'.2]
    exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨rfl, h1.symm, h2.symm⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩ rfl rfl

/-- The spanning family of `V_L` is orthonormal. -/
theorem VSHBasisFact.orthonormal_index (h : VSHBasisFact μ Φ Ψ) (L : ℕ) :
    Orthonormal ℂ (fun x : vshIndex L => vshL2 μ Φ Ψ x.1) :=
  h.orthonormal.comp
    (fun x : vshIndex L => (⟨x.1, mem_vshValid_of_mem_vshIndex x.2⟩ : vshValid))
    (fun _ _ hxy => Subtype.ext (congrArg (fun z : vshValid => z.1) hxy))

variable (μ) in
/-- The space `V_L = span{Φ_{ℓm}, Ψ_{ℓm} : 1 ≤ ℓ ≤ L, |m| ≤ ℓ}` (`eq:BandLimited`) in
`L²(S²; ℂ³)`. -/
noncomputable def bandLimitedL2 (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) :
    Submodule ℂ (Lp C3 2 μ) :=
  Submodule.span ℂ (Set.range fun x : vshIndex L => vshL2 μ Φ Ψ x.1)

instance (L : ℕ) : FiniteDimensional ℂ (bandLimitedL2 μ L Φ Ψ) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

instance (L : ℕ) : (bandLimitedL2 μ L Φ Ψ).HasOrthogonalProjection := by
  have : CompleteSpace (bandLimitedL2 μ L Φ Ψ) := FiniteDimensional.completeSpace ℂ _
  infer_instance

theorem vshL2_mem_bandLimitedL2 {L : ℕ} {x : Bool × (Σ _ : ℕ, ℤ)} (hx : x ∈ vshIndex L) :
    vshL2 μ Φ Ψ x ∈ bandLimitedL2 μ L Φ Ψ :=
  Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩

/-- The orthonormal basis of `V_L` formed by the `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L`. -/
theorem exists_orthonormalBasis (h : VSHBasisFact μ Φ Ψ) (L : ℕ) :
    ∃ b : OrthonormalBasis (vshIndex L) ℂ (bandLimitedL2 μ L Φ Ψ),
      ∀ x, (b x : Lp C3 2 μ) = vshL2 μ Φ Ψ x.1 := by
  classical
  have hon := h.orthonormal_index L
  let B : Module.Basis (vshIndex L) ℂ (bandLimitedL2 μ L Φ Ψ) :=
    Module.Basis.span hon.linearIndependent
  have hB : ∀ x, (B x : Lp C3 2 μ) = vshL2 μ Φ Ψ x.1 := fun x =>
    congrArg Subtype.val (Module.Basis.span_apply hon.linearIndependent x)
  have hBon : Orthonormal ℂ B := by
    rw [orthonormal_iff_ite] at hon ⊢
    intro x y
    rw [Submodule.coe_inner, hB, hB]
    exact hon x y
  exact ⟨B.toOrthonormalBasis hBon, fun x => by rw [Module.Basis.coe_toOrthonormalBasis, hB]⟩

/-- `V_L` has `2 ∑_{ℓ=1}^{L} (2ℓ+1) = 2(L(L+2))` spanning functions (`eq:BandLimitedDim`). -/
theorem card_vshIndex (L : ℕ) : Fintype.card (vshIndex L) = 2 * (L * (L + 2)) := by
  obtain ⟨hcard, hsum, hprod⟩ := degreeSum L
  rw [Fintype.card_coe, vshIndex, card_product, card_univ, Fintype.card_bool, hcard, hsum, hprod]

/-- `dim V_L = 2(L(L+2))` (`eq:BandLimitedDim`). -/
theorem finrank_bandLimitedL2 (h : VSHBasisFact μ Φ Ψ) (L : ℕ) :
    Module.finrank ℂ (bandLimitedL2 μ L Φ Ψ) = 2 * (L * (L + 2)) := by
  rw [bandLimitedL2, finrank_span_eq_card (h.orthonormal_index L).linearIndependent,
    card_vshIndex]

/-- The orthogonal projection onto `V_L` is the sum of the terms of degree at most `L`. -/
theorem starProjection_eq (h : VSHBasisFact μ Φ Ψ) (L : ℕ) (F : Lp C3 2 μ) :
    (bandLimitedL2 μ L Φ Ψ).starProjection F = ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (coeffA Φ F ℓ m • toL2 μ (Φ ℓ m) + coeffB Ψ F ℓ m • toL2 μ (Ψ ℓ m)) := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis h L
  rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum]
  push_cast
  simp only [hb]
  exact sum_vshIndex L (fun x => ⟪vshL2 μ Φ Ψ x, F⟫_ℂ • vshL2 μ Φ Ψ x)

/-- A normalized vector spherical harmonic of degree `> L` is orthogonal to `V_L`. -/
theorem inner_eq_zero_of_lt (h : VSHBasisFact μ Φ Ψ) {L : ℕ} {y : Bool × (Σ _ : ℕ, ℤ)}
    (hy : y ∈ vshValid) (hyL : L < y.2.1) {F : Lp C3 2 μ}
    (hF : F ∈ bandLimitedL2 μ L Φ Ψ) : ⟪vshL2 μ Φ Ψ y, F⟫_ℂ = 0 := by
  classical
  have hle : bandLimitedL2 μ L Φ Ψ ≤ (ℂ ∙ vshL2 μ Φ Ψ y)ᗮ := by
    rw [bandLimitedL2, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hon := h.orthonormal
    rw [orthonormal_iff_ite] at hon
    have := hon ⟨y, hy⟩ ⟨x.1, mem_vshValid_of_mem_vshIndex x.2⟩
    simp only at this
    rw [this, ite_eq_right_iff]
    intro hxy
    exfalso
    have he : y = x.1 := congrArg Subtype.val hxy
    have hx := le_of_mem_vshIndex x.2
    rw [← he] at hx
    omega
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hF)

end Basis

/-! ### Lemma `lem:BandLimitedBasis` -/

/-- **Lemma (Basis and Expansion of the Band-Limited Far Fields)**, `lem:BandLimitedBasis`.

(i) A far field `F ∈ 𝓕` lies in `V_L` iff `a_{ℓm} = b_{ℓm} = 0` for all `ℓ ≥ L+1`, `|m| ≤ ℓ`;
(ii) the `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L`, `|m| ≤ ℓ` form an orthonormal basis of `V_L`
with `2(L(L+2))` elements (and `dim V_L = 2(L(L+2))`, `eq:BandLimitedDim`);
(iii) every `F ∈ V_L` has the expansion `eq:BandLimitedCoefficients`, with
`a_{ℓm} = ∫ Φ_{ℓm}^H F dΩ` and `b_{ℓm} = ∫ Ψ_{ℓm}^H F dΩ`.

Hypotheses: `rem:VSHBasis` (orthonormality `eq:VSHBasisFact` and density in `𝓕`). -/
theorem bandLimitedBasis (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (μ : Measure UnitSphere)
    -- `rem:VSHBasis`, `eq:VSHBasisFact`: square integrable and orthonormal
    (h : VSHBasisFact μ Φ Ψ)
    -- `rem:VSHBasis`: the linear combinations lie in `𝓕` and are dense in `𝓕`
    (hdense : (Submodule.span ℂ (vshL2 μ Φ Ψ '' vshValid)).topologicalClosure =
      farFieldSpace μ) :
    (∀ F ∈ farFieldSpace μ, F ∈ bandLimitedL2 μ L Φ Ψ ↔
      ∀ ℓ : ℕ, L + 1 ≤ ℓ → ∀ m : ℤ, |m| ≤ (ℓ : ℤ) → coeffA Φ F ℓ m = 0 ∧ coeffB Ψ F ℓ m = 0) ∧
    (∃ b : OrthonormalBasis (vshIndex L) ℂ (bandLimitedL2 μ L Φ Ψ),
      ∀ x, (b x : Lp C3 2 μ) = vshL2 μ Φ Ψ x.1) ∧
    Fintype.card (vshIndex L) = 2 * (L * (L + 2)) ∧
    Module.finrank ℂ (bandLimitedL2 μ L Φ Ψ) = 2 * (L * (L + 2)) ∧
    (∀ F ∈ bandLimitedL2 μ L Φ Ψ,
      F = ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
        (coeffA Φ F ℓ m • toL2 μ (Φ ℓ m) + coeffB Ψ F ℓ m • toL2 μ (Ψ ℓ m)) ∧
      ∀ ℓ ∈ Icc 1 L, ∀ m ∈ Icc (-(ℓ : ℤ)) ℓ,
        coeffA Φ F ℓ m = ∫ s, star (Φ ℓ m s).ofLp ⬝ᵥ (F s).ofLp ∂μ ∧
        coeffB Ψ F ℓ m = ∫ s, star (Ψ ℓ m s).ofLp ⬝ᵥ (F s).ofLp ∂μ) := by
  -- `V_L ⊆ 𝓕`.
  have hVle : bandLimitedL2 μ L Φ Ψ ≤ farFieldSpace μ := by
    rw [← hdense, bandLimitedL2, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨x.1, mem_vshValid_of_mem_vshIndex x.2, rfl⟩)
  refine ⟨fun F hF => ⟨?_, ?_⟩, exists_orthonormalBasis h L, card_vshIndex L,
    finrank_bandLimitedL2 h L, fun F hF => ⟨?_, ?_⟩⟩
  · -- Equivalence, "only if": orthonormality `eq:VSHBasisFact`.
    intro hFV ℓ hℓ m hm
    exact ⟨inner_eq_zero_of_lt h (y := (true, ⟨ℓ, m⟩)) (mem_vshValid.mpr ⟨by omega, hm⟩)
        (show L < ℓ by omega) hFV,
      inner_eq_zero_of_lt h (y := (false, ⟨ℓ, m⟩)) (mem_vshValid.mpr ⟨by omega, hm⟩)
        (show L < ℓ by omega) hFV⟩
  · -- Equivalence, "if": `F - P F` is orthogonal to all `Φ_{ℓm}`, `Ψ_{ℓm}`, hence to their
    -- closed span `𝓕`, which contains it, so `F = P F ∈ V_L`.
    intro hcoef
    set P := (bandLimitedL2 μ L Φ Ψ).starProjection F with hP
    have hPV : P ∈ bandLimitedL2 μ L Φ Ψ := Submodule.starProjection_apply_mem _ F
    have hGperp : F - P ∈ (bandLimitedL2 μ L Φ Ψ)ᗮ := Submodule.sub_starProjection_mem_orthogonal F
    have hGall : Submodule.span ℂ (vshL2 μ Φ Ψ '' vshValid) ≤ (ℂ ∙ (F - P))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      by_cases hyL : y.2.1 ≤ L
      · -- degree at most `L`: `Φ_{ℓm}`, `Ψ_{ℓm} ∈ V_L`
        have hyI : y ∈ vshIndex L := by
          obtain ⟨b, ℓ, m⟩ := y
          rw [mem_vshIndex_iff]
          exact ⟨⟨(mem_vshValid.mp hy).1, hyL⟩, (mem_vshValid.mp hy).2⟩
        exact Submodule.inner_right_of_mem_orthogonal (vshL2_mem_bandLimitedL2 hyI) hGperp
      · -- degree at least `L+1`: vanishing coefficients and orthogonality to `V_L`
        rw [inner_sub_right, inner_eq_zero_of_lt h hy (by omega) hPV, sub_zero]
        obtain ⟨b, ℓ, m⟩ := y
        have hy' := mem_vshValid.mp hy
        have hc := hcoef ℓ (by simp only at hyL; omega) m hy'.2
        cases b
        · exact hc.2
        · exact hc.1
    have hclos : farFieldSpace μ ≤ (ℂ ∙ (F - P))ᗮ := by
      rw [← hdense]
      exact Submodule.topologicalClosure_minimal _ hGall (Submodule.isClosed_orthogonal _)
    have hGmem : F - P ∈ farFieldSpace μ := Submodule.sub_mem _ hF (hVle hPV)
    have hGG : ⟪F - P, F - P⟫_ℂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hclos hGmem)
    have hFP : F = P := sub_eq_zero.mp (inner_self_eq_zero.mp hGG)
    rw [hFP]
    exact hPV
  · -- Expansion: `F = P F`.
    rw [← starProjection_eq h L F]
    exact (Submodule.starProjection_eq_self_iff.mpr hF).symm
  · -- Coefficients as integrals (`eq:ip_far_fields`).
    intro ℓ hℓ m hm
    obtain ⟨h1, h2⟩ := valid_of_mem hℓ hm
    constructor
    · rw [coeffA, ffInner, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toL2_ae (h.memLp_Φ ℓ m h1 h2)] with s hs
      simp only [hs]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    · rw [coeffB, ffInner, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toL2_ae (h.memLp_Ψ ℓ m h1 h2)] with s hs
      simp only [hs]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-! ### Lemma `lem:SincKernelProperties` -/

/-- The `j`-th column of the matrix `K_L(r̂, ŝ)`, as a vector of `ℂ³`. -/
noncomputable def kernelColumn (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (r s : UnitSphere)
    (j : Fin 3) : C3 :=
  WithLp.toLp 2 fun i => sincKernel L Φ Ψ r s i j

section Properties

variable {μ : Measure UnitSphere} {L : ℕ} {Φ Ψ : ℕ → ℤ → UnitSphere → C3}

/-- Every element of `V_L` (as a finite linear combination of the functions `Φ_{ℓm}`, `Ψ_{ℓm}`)
is square integrable, and its class lies in `V_L ⊆ L²(S²; ℂ³)`. -/
theorem memLp_toL2_mem_of_mem_bandLimited
    (hΦ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Φ ℓ m) 2 μ)
    (hΨ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Ψ ℓ m) 2 μ)
    {f : UnitSphere → C3} (hf : f ∈ bandLimited L Φ Ψ) :
    MemLp f 2 μ ∧ toL2 μ f ∈ bandLimitedL2 μ L Φ Ψ := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨memLp_vshFamily hΦ hΨ (mem_vshValid_of_mem_vshIndex y.2),
      vshL2_mem_bandLimitedL2 y.2⟩
  | zero => exact ⟨MemLp.zero, by rw [toL2_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    exact ⟨hx.1.add hy.1, by rw [toL2_add hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
  | smul a x _ hx =>
    exact ⟨hx.1.const_smul a, by rw [toL2_smul a hx.1]; exact Submodule.smul_mem _ a hx.2⟩

/-- The `j`-th column of `K_L(r̂, ŝ)` is `K_L(r̂, ŝ) e_j`. -/
theorem kernelColumn_eq (r s : UnitSphere) (j : Fin 3) :
    kernelColumn L Φ Ψ r s j = kernelApply L Φ Ψ r s (EuclideanSpace.single j 1) := by
  ext i
  simp [kernelColumn, kernelApply]

end Properties

/-- **Lemma (Properties of the Vector Sinc Kernel)**, `lem:SincKernelProperties`.

For every `ŝ` and every column index `j`, the `j`-th column of `K_L(·, ŝ)` lies in `V_L` (as a
finite linear combination of the `Φ_{ℓm}`, `Ψ_{ℓm}`, and as an element of `L²(S²; ℂ³)`), and
`K_L(r̂, ŝ)^H = K_L(ŝ, r̂)`, `r̂^T K_L(r̂, ŝ) = 0^T`, `K_L(r̂, ŝ) ŝ = 0`
(`eq:SincKernelProperties`).

Hypotheses: square integrability of the `Φ_{ℓm}`, `Ψ_{ℓm}` (`rem:VSHBasis`) and their
tangentiality (`rem:VSHTangential`). -/
theorem sincKernelProperties (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (μ : Measure UnitSphere)
    -- `rem:VSHBasis`: the `Φ_{ℓm}`, `Ψ_{ℓm}` are elements of `L²(S²; ℂ³)`
    (hΦ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Φ ℓ m) 2 μ)
    (hΨ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → MemLp (Ψ ℓ m) 2 μ)
    -- `rem:VSHTangential`
    (htΦ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → IsTangential (Φ ℓ m))
    (htΨ : ∀ (ℓ : ℕ) (m : ℤ), 1 ≤ ℓ → |m| ≤ (ℓ : ℤ) → IsTangential (Ψ ℓ m)) :
    (∀ s : UnitSphere, ∀ j : Fin 3,
      (fun r => kernelColumn L Φ Ψ r s j) ∈ bandLimited L Φ Ψ ∧
      MemLp (fun r => kernelColumn L Φ Ψ r s j) 2 μ ∧
      toL2 μ (fun r => kernelColumn L Φ Ψ r s j) ∈ bandLimitedL2 μ L Φ Ψ) ∧
    (∀ r s : UnitSphere, (sincKernel L Φ Ψ r s)ᴴ = sincKernel L Φ Ψ s r) ∧
    (∀ r s : UnitSphere, Matrix.vecMul (toC3 r).ofLp (sincKernel L Φ Ψ r s) = 0) ∧
    (∀ r s : UnitSphere, (sincKernel L Φ Ψ r s).mulVec (toC3 s).ofLp = 0) := by
  refine ⟨fun s j => ?_, fun r s => ?_, fun r s => ?_, fun r s => ?_⟩
  · -- Columns: linear combinations of the `Φ_{ℓm}`, `Ψ_{ℓm}` (first line of `eq:SincKernel`).
    have hmem : (fun r => kernelColumn L Φ Ψ r s j) ∈ bandLimited L Φ Ψ := by
      simp only [kernelColumn_eq]
      exact kernelApply_mem_bandLimited L Φ Ψ s _
    exact ⟨hmem, memLp_toL2_mem_of_mem_bandLimited hΦ hΨ hmem⟩
  · -- Hermitian: `(u v^H)^H = v u^H` for every term.
    simp only [sincKernel, Matrix.conjTranspose_sum, Matrix.conjTranspose_add,
      Matrix.conjTranspose_vecMulVec, star_star]
  · -- `r̂^T Φ_{ℓm}(r̂) = r̂^T Ψ_{ℓm}(r̂) = 0` (`eq:VSHTangentialProducts`).
    simp only [sincKernel, Matrix.vecMul_sum, Matrix.vecMul_add, Matrix.vecMul_vecMulVec]
    refine sum_eq_zero fun ℓ hℓ => sum_eq_zero fun m hm => ?_
    obtain ⟨h1, h2⟩ := valid_of_mem hℓ hm
    have e1 : (toC3 r).ofLp ⬝ᵥ (Φ ℓ m r).ofLp = 0 := htΦ ℓ m h1 h2 r
    have e2 : (toC3 r).ofLp ⬝ᵥ (Ψ ℓ m r).ofLp = 0 := htΨ ℓ m h1 h2 r
    rw [e1, e2, zero_smul, zero_smul, add_zero]
  · -- `Φ_{ℓm}(ŝ)^H ŝ = Ψ_{ℓm}(ŝ)^H ŝ = 0`, since `ŝ` is real (`eq:VSHTangentialProducts`).
    simp only [sincKernel, Matrix.sum_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
    refine sum_eq_zero fun ℓ hℓ => sum_eq_zero fun m hm => ?_
    obtain ⟨h1, h2⟩ := valid_of_mem hℓ hm
    have hconj : ∀ v : C3, star v.ofLp ⬝ᵥ (toC3 s).ofLp = conj (dotR s v) := by
      intro v
      simp only [dotR, toC3, dotProduct, map_sum, map_mul, Complex.conj_ofReal, Pi.star_apply,
        RCLike.star_def]
      exact sum_congr rfl fun i _ => mul_comm _ _
    rw [hconj, hconj, htΦ ℓ m h1 h2 s, htΨ ℓ m h1 h2 s, map_zero, MulOpposite.op_zero,
      zero_smul, zero_smul, add_zero]

/-! ### Lemma `lem:SincKernelReproducing` -/

section Reproducing

variable {μ : Measure UnitSphere} {Φ Ψ : ℕ → ℤ → UnitSphere → C3}

/-- A finite linear combination of the `Φ_{ℓm}`, `Ψ_{ℓm}` with `1 ≤ ℓ ≤ L` is square integrable,
and its class is the same linear combination of the classes. -/
theorem memLp_toL2_comb (h : VSHBasisFact μ Φ Ψ) (L : ℕ) (α β : ℕ → ℤ → ℂ) :
    MemLp (∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m)) 2 μ ∧
    toL2 μ (∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m)) =
      ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
        (α ℓ m • toL2 μ (Φ ℓ m) + β ℓ m • toL2 μ (Ψ ℓ m)) := by
  have hterm : ∀ ℓ ∈ Icc 1 L, ∀ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      MemLp (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m) 2 μ ∧
      toL2 μ (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m) =
        α ℓ m • toL2 μ (Φ ℓ m) + β ℓ m • toL2 μ (Ψ ℓ m) := by
    intro ℓ hℓ m hm
    obtain ⟨h1, h2⟩ := valid_of_mem hℓ hm
    have hΦ := h.memLp_Φ ℓ m h1 h2
    have hΨ := h.memLp_Ψ ℓ m h1 h2
    refine ⟨(hΦ.const_smul (α ℓ m)).add (hΨ.const_smul (β ℓ m)), ?_⟩
    rw [toL2_add (hΦ.const_smul (α ℓ m)) (hΨ.const_smul (β ℓ m)), toL2_smul _ hΦ,
      toL2_smul _ hΨ]
  have hinner : ∀ ℓ ∈ Icc 1 L,
      MemLp (∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m)) 2 μ ∧
      toL2 μ (∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m)) =
        ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (α ℓ m • toL2 μ (Φ ℓ m) + β ℓ m • toL2 μ (Ψ ℓ m)) := by
    intro ℓ hℓ
    obtain ⟨hm1, hm2⟩ := toL2_sum (μ := μ) (Icc (-(ℓ : ℤ)) ℓ)
      (fun m => α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m) fun m hm => (hterm ℓ hℓ m hm).1
    exact ⟨hm1, by rw [hm2]; exact sum_congr rfl fun m hm => (hterm ℓ hℓ m hm).2⟩
  obtain ⟨h1, h2⟩ := toL2_sum (μ := μ) (Icc 1 L)
    (fun ℓ => ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ, (α ℓ m • Φ ℓ m + β ℓ m • Ψ ℓ m))
    fun ℓ hℓ => (hinner ℓ hℓ).1
  exact ⟨h1, by rw [h2]; exact sum_congr rfl fun ℓ hℓ => (hinner ℓ hℓ).2⟩

/-- For a square-integrable `f`, the integrand `K_L(r̂, ŝ) f(ŝ)` is integrable, and the integral is
`∑_{ℓ,m} [⟨f, Φ_{ℓm}⟩_𝓕 Φ_{ℓm}(r̂) + ⟨f, Ψ_{ℓm}⟩_𝓕 Ψ_{ℓm}(r̂)]` (`eq:SincKernelTerm`,
`eq:SincKernelProjection`). -/
theorem integral_kernelApply (h : VSHBasisFact μ Φ Ψ) (L : ℕ) {f : UnitSphere → C3}
    (hf : MemLp f 2 μ) (r : UnitSphere) :
    Integrable (fun s => kernelApply L Φ Ψ r s (f s)) μ ∧
    ∫ s, kernelApply L Φ Ψ r s (f s) ∂μ = ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (⟪toL2 μ (Φ ℓ m), toL2 μ f⟫_ℂ • Φ ℓ m r + ⟪toL2 μ (Ψ ℓ m), toL2 μ f⟫_ℂ • Ψ ℓ m r) := by
  simp only [kernelApply_eq]
  have hA : ∀ ℓ ∈ Icc 1 L, ∀ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      Integrable (fun s => ⟪Φ ℓ m s, f s⟫_ℂ • Φ ℓ m r) μ := fun ℓ hℓ m hm =>
    (integrable_inner_of_memLp (h.memLp_Φ ℓ m (valid_of_mem hℓ hm).1 (valid_of_mem hℓ hm).2)
      hf).smul_const _
  have hB : ∀ ℓ ∈ Icc 1 L, ∀ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      Integrable (fun s => ⟪Ψ ℓ m s, f s⟫_ℂ • Ψ ℓ m r) μ := fun ℓ hℓ m hm =>
    (integrable_inner_of_memLp (h.memLp_Ψ ℓ m (valid_of_mem hℓ hm).1 (valid_of_mem hℓ hm).2)
      hf).smul_const _
  have hm_int : ∀ ℓ ∈ Icc 1 L, Integrable (fun s => ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
      (⟪Φ ℓ m s, f s⟫_ℂ • Φ ℓ m r + ⟪Ψ ℓ m s, f s⟫_ℂ • Ψ ℓ m r)) μ := fun ℓ hℓ =>
    integrable_finsetSum _ fun m hm => (hA ℓ hℓ m hm).add (hB ℓ hℓ m hm)
  refine ⟨integrable_finsetSum _ hm_int, ?_⟩
  rw [integral_finsetSum _ hm_int]
  refine sum_congr rfl fun ℓ hℓ => ?_
  rw [integral_finsetSum (f := fun m s => ⟪Φ ℓ m s, f s⟫_ℂ • Φ ℓ m r + ⟪Ψ ℓ m s, f s⟫_ℂ • Ψ ℓ m r)
    _ fun m hm => (hA ℓ hℓ m hm).add (hB ℓ hℓ m hm)]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h1, h2⟩ := valid_of_mem hℓ hm
  rw [integral_add (hA ℓ hℓ m hm) (hB ℓ hℓ m hm), integral_smul_const, integral_smul_const,
    integral_inner_of_memLp (h.memLp_Φ ℓ m h1 h2) hf,
    integral_inner_of_memLp (h.memLp_Ψ ℓ m h1 h2) hf]

end Reproducing

/-- **Lemma (Reproducing Property)**, `lem:SincKernelReproducing`.

For every `F ∈ L²(S²; ℂ³)` (in particular every `F ∈ 𝓕`) and every `r̂`, the integrand
`K_L(r̂, ŝ) F(ŝ)` is integrable; the function `r̂ ↦ ∫ K_L(r̂, ŝ) F(ŝ) dΩ(ŝ)`
(`eq:SincKernelIntegral`) is square integrable and its class is the orthogonal projection of `F`
onto `V_L`.  In particular, every `F ∈ V_L` (a finite linear combination of the `Φ_{ℓm}`,
`Ψ_{ℓm}`, `def:BandLimited`) satisfies `F(r̂) = ∫ K_L(r̂, ŝ) F(ŝ) dΩ(ŝ)` for every `r̂ ∈ S²`
(`eq:SincKernelReproducing`).

Hypothesis: `rem:VSHBasis` (orthonormality `eq:VSHBasisFact`). -/
theorem sincKernelReproducing (L : ℕ) (Φ Ψ : ℕ → ℤ → UnitSphere → C3) (μ : Measure UnitSphere)
    -- `rem:VSHBasis`, `eq:VSHBasisFact`: square integrable and orthonormal
    (h : VSHBasisFact μ Φ Ψ) :
    (∀ F : Lp C3 2 μ, ∀ r : UnitSphere,
      Integrable (fun s => kernelApply L Φ Ψ r s (F s)) μ) ∧
    (∀ F : Lp C3 2 μ,
      MemLp (fun r => ∫ s, kernelApply L Φ Ψ r s (F s) ∂μ) 2 μ ∧
      toL2 μ (fun r => ∫ s, kernelApply L Φ Ψ r s (F s) ∂μ) =
        (bandLimitedL2 μ L Φ Ψ).starProjection F) ∧
    (∀ F ∈ bandLimited L Φ Ψ, ∀ r : UnitSphere,
      F r = ∫ s, kernelApply L Φ Ψ r s (F s) ∂μ) := by
  refine ⟨fun F r => (integral_kernelApply h L (Lp.memLp F) r).1, fun F => ?_, fun F hF r => ?_⟩
  · -- The integral is the projection (`eq:SincKernelProjection`).
    have hfun : (fun r => ∫ s, kernelApply L Φ Ψ r s (F s) ∂μ) =
        ∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
          (coeffA Φ F ℓ m • Φ ℓ m + coeffB Ψ F ℓ m • Ψ ℓ m) := by
      funext r
      rw [(integral_kernelApply h L (Lp.memLp F) r).2, toL2_coeFn F]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply]
      rfl
    obtain ⟨hm, hL⟩ := memLp_toL2_comb (μ := μ) h L (coeffA Φ F) (coeffB Ψ F)
    rw [hfun, starProjection_eq h L F]
    exact ⟨hm, hL⟩
  · -- `F ∈ V_L`: `F = ∑ c_x (Φ/Ψ)_x`, and the coefficients of `F` are the `c_x`.
    rw [bandLimited, Submodule.mem_span_range_iff_exists_fun] at hF
    obtain ⟨c, rfl⟩ := hF
    have hmem : ∀ x ∈ (univ : Finset (vshIndex L)),
        MemLp (c x • vshBasisFamily L Φ Ψ x) 2 μ :=
      fun x _ => (h.memLp (mem_vshValid_of_mem_vshIndex x.2)).const_smul (c x)
    obtain ⟨hFm, hFL⟩ := toL2_sum (μ := μ) univ _ hmem
    have hFL' : toL2 μ (∑ x, c x • vshBasisFamily L Φ Ψ x) =
        ∑ x, c x • vshL2 μ Φ Ψ x.1 := by
      rw [hFL]
      exact sum_congr rfl fun x _ =>
        toL2_smul _ (h.memLp (mem_vshValid_of_mem_vshIndex x.2))
    have hcoef : ∀ x : vshIndex L,
        ⟪vshL2 μ Φ Ψ x.1, toL2 μ (∑ x, c x • vshBasisFamily L Φ Ψ x)⟫_ℂ = c x := by
      intro x
      rw [hFL']
      exact (h.orthonormal_index L).inner_right_fintype c x
    rw [(integral_kernelApply h L hFm r).2,
      show (∑ ℓ ∈ Icc 1 L, ∑ m ∈ Icc (-(ℓ : ℤ)) ℓ,
          (⟪toL2 μ (Φ ℓ m), toL2 μ (∑ x, c x • vshBasisFamily L Φ Ψ x)⟫_ℂ • Φ ℓ m r +
            ⟪toL2 μ (Ψ ℓ m), toL2 μ (∑ x, c x • vshBasisFamily L Φ Ψ x)⟫_ℂ • Ψ ℓ m r)) =
          ∑ y : vshIndex L, ⟪vshL2 μ Φ Ψ y.1,
            toL2 μ (∑ x, c x • vshBasisFamily L Φ Ψ x)⟫_ℂ • vshFamily Φ Ψ y.1 r from
        (sum_vshIndex L (fun y => ⟪vshL2 μ Φ Ψ y,
          toL2 μ (∑ x, c x • vshBasisFamily L Φ Ψ x)⟫_ℂ • vshFamily Φ Ψ y r)).symm]
    simp only [hcoef, Finset.sum_apply, Pi.smul_apply]
    rfl

end SincKernel

end Thesis
