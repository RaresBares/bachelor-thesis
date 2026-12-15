/-
Lemma (Singular Value Decomposition with a Single Index), proofs/07_FarFieldRepresentation.tex,
label `lem:FarFieldSingleIndex`.

There exists a numbering of the modes (`def:FarFieldModes`).  Let `(v_n, σ_n, u_n)_{n∈ℕ}` be the
triples `eq:FarField_triples` of a numbering of the modes.  Then
  `T v_n = σ_n u_n` for every `n ∈ ℕ`,                        (`eq:FarField_svd_single_index`)
the sequence `(v_n)` is orthonormal in the space of current densities, and the sequence `(u_n)`
is an orthonormal basis of the far-field space.

Theorem (Interpolation Error), proofs/23_InterpolationError.tex, label `thm:InterpolationError`.

Let `J` be in the unit ball, `F = T J`, and let `S_L` be the tail sums (`def:FarFieldTail`).
Then, for every `L ∈ ℕ`,
  `‖F - I_L F‖² ≤ max_{ℓ>L} max(σ^TE_ℓ, σ^TM_ℓ)² + S_L² ≤ 2 S_L²`.   (`eq:InterpolationError`)

Modelling.
* `ℕ = {1, 2, …}` of the thesis.  A mode (`def:FarFieldModes`) is the structure `Mode` (type
  `TE`/`TM`, degree `ℓ ≥ 1`, order `m ∈ ℤ` with `-ℓ ≤ m ≤ ℓ`), and a numbering is an equivalence
  `ℕ+ ≃ Mode`.  A family labeled by type, degree and order, given by its TE part and its TM part
  `fTE fTM : ℕ → ℤ → α`, is turned into a family on modes by `Mode.sel fTE fTM`; the `n`-th
  triple `eq:FarField_triples` is `(sel v^TE v^TM (ν n), sel σ^TE σ^TM (ν n), sel Φ Ψ (ν n))`.
* The space of current densities `E` and the far-field space `F` (resp. `H`) are abstract
  complex inner product spaces (the far-field space is complete), and the far-field operator is
  a continuous linear map `T : E →L[ℂ] F`.  The right singular vectors `v^TE_{ℓm}`,
  `v^TM_{ℓm}` (`= i^{ℓ+1} M̂^reg_{ℓm}`, `i^{ℓ+2} N̂^reg_{ℓm}`), the singular values and the
  normalized vector spherical harmonics `Φ_{ℓm} = u^TE_{ℓm}`, `Ψ_{ℓm} = u^TM_{ℓm}` are arbitrary
  families with the properties below; their explicit formulas `eq:FF_sv_TE`, `eq:FF_sv_TM` are
  not needed.  "Orthonormal basis" is `HilbertBasis`.
* Interpolation error.  Continuous tangential fields on `S²` form an abstract `ℂ`-module `C`
  with a linear map `emb : C → H` (the class of a field in the far-field space) and values
  `ev c r̂ ∈ ℂ³` at `r̂ ∈ S²` (`S²` the unit sphere of `ℝ³`).  For each band limit `L`, the
  band-limited space `V_L` is a submodule of `H` with an orthogonal projection, the
  interpolation operator is a linear map `I_L : C → H`, and the sampling points and weights are
  `p̂_q ∈ S²`, `w_q ∈ ℝ`, `q ∈ Fin Q_L`.  `F_{≤L}` is the orthogonal projection of `F` onto
  `V_L` and `F_{>L} = F - F_{≤L}` (`def:FarFieldTail`).  Since the interpolant needs a
  continuous representative, the theorem states that `F` has one (`∃ c, emb c = F`) and bounds
  `‖F - I_L c‖` for every such `c`.
* `S_L² = ∑_{ℓ>L} (2ℓ+1)((σ^TE_ℓ)² + (σ^TM_ℓ)²)` is `tailSumSq` (a `tsum` over `{ℓ // L < ℓ}`),
  `S_L = √(S_L²)` is `tailSum`, and `max_{ℓ>L} max(σ^TE_ℓ, σ^TM_ℓ)²` is `tailMax`, written as a
  supremum; `InterpError.tailMax_attained` proves that this supremum is attained, i.e. is the
  maximum of the thesis.
* The coefficients `x_{ℓm}`, `y_{ℓm}` (`eq:FarField_coefficients`) are `⟨J, v^s_{ℓm}⟩`, written
  `inner ℂ (v^s_{ℓm}) J` (Mathlib's inner product is conjugate linear in the first argument).
  The double series `∑_{ℓ>L} ∑_m` of `eq:TailRepresentation` is an unconditional sum over the
  modes with `ℓ > L` (equivalent for an orthonormal series with square-summable coefficients).

Assumptions (results of other thesis statements, not formalized in this file).
For `lem:FarFieldSingleIndex`:
* `thm:FFSingularValues`, `eq:FF_svd`: `T v^TE_{ℓm} = σ^TE_ℓ Φ_{ℓm}`, `T v^TM_{ℓm} = σ^TM_ℓ Ψ_{ℓm}`
  (with `eq:left_singular_vectors`).
* `thm:FFSingularValues`: the right singular vectors `eq:FF_right_singular_vectors` form an
  orthonormal family indexed by the modes.
* `lem:vsh_orthonormal` (as in `rem:FFAdjVSHBasis`, `eq:FFAdjVSH_basis`): `Φ_{ℓm}`, `Ψ_{ℓm}` form
  a Hilbert basis indexed by the modes.
For `thm:InterpolationError`:
* `thm:FFSingularValues`: `σ^TE_ℓ, σ^TM_ℓ > 0`, and the right singular vectors are orthonormal.
* `eq:VSHBasisFact` (`lem:vsh_orthonormal`): `Φ_{ℓm}`, `Ψ_{ℓm}` are orthonormal.
* `lem:TailSumFinite`: `S_L` is finite for every `L`.
* `rem:TailExpansion`, first statement of `eq:TailRepresentation`:
  `F_{>L} = ∑_{ℓ>L, m} [σ^TE_ℓ x_{ℓm} Φ_{ℓm} + σ^TM_ℓ y_{ℓm} Ψ_{ℓm}]` in `H`.
  (The second statement, Bessel's inequality `∑ (|x_{ℓm}|² + |y_{ℓm}|²) ≤ ‖J‖² ≤ 1`, is proved
  here from the orthonormality of the right singular vectors.)
* `lem:TailPointwise`: for `L = 0`, `F = F_{>0}` is a continuous tangential field; for `L ≥ 1`,
  `F_{>L}` is a continuous tangential field with `|F_{>L}(r̂)|² ≤ S_L²/(4π)` (`eq:TailPointwise`).
* `lem:InterpolationProjection` (`eq:InterpolationProjection`): `I_L G ∈ V_L` (with `I_L` linear).
* `thm:SphereInterpolation`: `I_L G = G` for every continuous tangential `G` in `V_L`.
* `lem:SpherePointsProperties` (`eq:SphereWeightsSum`): `w_q > 0` and `∑_q w_q = 4π`.
* `lem:AliasingBound` (`eq:AliasingBound`): `‖I_L G‖² ≤ ∑_q w_q |G(p̂_q)|²`.

Everything else is proved: the existence of a numbering (the modes are countably infinite),
the transfer of the SVD identities, the orthonormality and the Hilbert basis to the single
index; and, for the theorem, the Pythagorean decomposition `eq:ErrorDecomposition` (with
`eq:InterpolationLowPart`, `eq:CutOffAliasingOrthogonal`), the cut-off bound
`eq:CutOffBound` (Parseval for an orthonormal series and Bessel's inequality), the existence of
the maximum over `ℓ > L`, the aliasing bound `eq:AliasingTermBound` (directly from the
pointwise bound),
`eq:MaximumBelowTail` and the final chain `eq:InterpolationErrorChain`.
-/
import Mathlib

open Complex

namespace Thesis

/-- The type of a mode, TE or TM (`def:FarFieldModes`). -/
inductive ModeType
  | TE
  | TM
  deriving DecidableEq

instance : Countable ModeType :=
  ⟨⟨fun s => match s with | .TE => 0 | .TM => 1, by intro a b; cases a <;> cases b <;> simp⟩⟩

/-- A mode `(s, ℓ, m)` (`def:FarFieldModes`): a type `s ∈ {TE, TM}`, a degree `ℓ ∈ ℕ = {1, 2, …}`
and an order `m ∈ {-ℓ, …, ℓ}`. -/
@[ext]
structure Mode where
  s : ModeType
  ℓ : ℕ
  m : ℤ
  one_le : 1 ≤ ℓ
  neg_le : -(ℓ : ℤ) ≤ m
  le : m ≤ ℓ

namespace Mode

/-- The object that a family labeled by type, degree and order assigns to a mode:
`fTE ℓ m` for a TE mode and `fTM ℓ m` for a TM mode. -/
def sel {α : Type*} (fTE fTM : ℕ → ℤ → α) (μ : Mode) : α :=
  match μ.s with
  | .TE => fTE μ.ℓ μ.m
  | .TM => fTM μ.ℓ μ.m

theorem toTriple_injective :
    Function.Injective fun μ : Mode => (μ.s, μ.ℓ, μ.m) := by
  intro μ ν h
  simp only [Prod.mk.injEq] at h
  exact Mode.ext h.1 h.2.1 h.2.2

instance : Countable Mode := toTriple_injective.countable

instance : Infinite Mode :=
  Infinite.of_injective (fun n : ℕ => (⟨.TE, n + 1, 0, by omega, by omega, by omega⟩ : Mode))
    (by intro a b h; have := congrArg Mode.ℓ h; simpa using this)

end Mode

/-- **Lemma (Singular Value Decomposition with a Single Index)**, `lem:FarFieldSingleIndex`,
first part: there exists a numbering of the modes, i.e. a bijection `ℕ → modes`
(`def:FarFieldModes`). -/
theorem exists_numbering : Nonempty (ℕ+ ≃ Mode) := by
  -- The set of all modes is countably infinite.
  exact nonempty_equiv_of_countable

/-- **Lemma (Singular Value Decomposition with a Single Index)**, `lem:FarFieldSingleIndex`,
second part: for every numbering `ν` of the modes, the triples `eq:FarField_triples`
`(v_n, σ_n, u_n) = (sel v^TE v^TM (ν n), sel σ^TE σ^TM (ν n), sel Φ Ψ (ν n))` satisfy
`T v_n = σ_n u_n` (`eq:FarField_svd_single_index`), `(v_n)` is orthonormal, and `(u_n)` is an
orthonormal basis (Hilbert basis) of the far-field space. -/
theorem farFieldSingleIndex
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (σTE σTM : ℕ → ℝ) (vTE vTM : ℕ → ℤ → E) (Φ Ψ : ℕ → ℤ → F)
    -- `thm:FFSingularValues`, the identities for `T` in `eq:FF_svd`
    (hTE : ∀ ℓ : ℕ, ∀ m : ℤ, 1 ≤ ℓ → -(ℓ : ℤ) ≤ m → m ≤ ℓ →
      T (vTE ℓ m) = (σTE ℓ : ℂ) • Φ ℓ m)
    (hTM : ∀ ℓ : ℕ, ∀ m : ℤ, 1 ≤ ℓ → -(ℓ : ℤ) ≤ m → m ≤ ℓ →
      T (vTM ℓ m) = (σTM ℓ : ℂ) • Ψ ℓ m)
    -- `thm:FFSingularValues`, the right singular vectors `eq:FF_right_singular_vectors` are
    -- orthonormal
    (hv : Orthonormal ℂ (Mode.sel vTE vTM))
    -- `lem:vsh_orthonormal` (`rem:FFAdjVSHBasis`): `eq:FFAdjVSH_basis` is an orthonormal basis
    (hu : ∃ b : HilbertBasis Mode ℂ F, ⇑b = Mode.sel Φ Ψ)
    (ν : ℕ+ ≃ Mode) :
    (∀ n : ℕ+, T (Mode.sel vTE vTM (ν n)) =
        ((Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) (ν n) : ℝ) : ℂ) • Mode.sel Φ Ψ (ν n)) ∧
    Orthonormal ℂ (fun n : ℕ+ => Mode.sel vTE vTM (ν n)) ∧
    ∃ b : HilbertBasis ℕ+ ℂ F, ⇑b = fun n : ℕ+ => Mode.sel Φ Ψ (ν n) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `eq:FF_svd` for the `n`-th mode gives `eq:FarField_svd_single_index`.
    intro n
    obtain ⟨s, ℓ, m, h1, h2, h3⟩ := ν n
    cases s
    · exact hTE ℓ m h1 h2 h3
    · exact hTM ℓ m h1 h2 h3
  · -- The numbering is injective, so `(v_n)` lists the orthonormal system exactly once.
    exact hv.comp ν ν.injective
  · -- The numbering is surjective, so `(u_n)` lists the orthonormal basis exactly once.
    obtain ⟨b, hb⟩ := hu
    have hon : Orthonormal ℂ (fun n : ℕ+ => Mode.sel Φ Ψ (ν n)) := by
      rw [← hb]; exact b.orthonormal.comp ν ν.injective
    have hrange : Set.range (fun n : ℕ+ => Mode.sel Φ Ψ (ν n)) = Set.range ⇑b := by
      rw [hb]; exact ν.surjective.range_comp (Mode.sel Φ Ψ)
    refine ⟨HilbertBasis.mk hon ?_, HilbertBasis.coe_mk _ _⟩
    rw [hrange, b.dense_span]

/-! ### Interpolation error -/

/-- The term `(2ℓ+1)((σ^TE_ℓ)² + (σ^TM_ℓ)²)` of the tail sum `eq:SL`. -/
noncomputable def tailTerm (σTE σTM : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (2 * ℓ + 1) * (σTE ℓ ^ 2 + σTM ℓ ^ 2)

/-- The square `S_L² = ∑_{ℓ > L} (2ℓ+1)((σ^TE_ℓ)² + (σ^TM_ℓ)²)` of the tail sum (`eq:SL`,
`def:FarFieldTail`). -/
noncomputable def tailSumSq (σTE σTM : ℕ → ℝ) (L : ℕ) : ℝ :=
  ∑' ℓ : {ℓ : ℕ // L < ℓ}, tailTerm σTE σTM ℓ

/-- The tail sum `S_L`, the nonnegative square root of `S_L²` (`def:FarFieldTail`). -/
noncomputable def tailSum (σTE σTM : ℕ → ℝ) (L : ℕ) : ℝ :=
  Real.sqrt (tailSumSq σTE σTM L)

/-- `max_{ℓ > L} max(σ^TE_ℓ, σ^TM_ℓ)²`, written as a supremum; `tailMax_attained` shows that it is
attained. -/
noncomputable def tailMax (σTE σTM : ℕ → ℝ) (L : ℕ) : ℝ :=
  ⨆ ℓ : {ℓ : ℕ // L < ℓ}, max (σTE ℓ) (σTM ℓ) ^ 2

namespace InterpError

variable {σTE σTM : ℕ → ℝ}

theorem maxSq_le_tailTerm (hTE : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hTM : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : max (σTE ℓ) (σTM ℓ) ^ 2 ≤ tailTerm σTE σTM ℓ := by
  have h1 := hTE ℓ hℓ
  have h2 := hTM ℓ hℓ
  have hsq : max (σTE ℓ) (σTM ℓ) ^ 2 ≤ σTE ℓ ^ 2 + σTM ℓ ^ 2 := by
    rcases le_total (σTE ℓ) (σTM ℓ) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  unfold tailTerm
  have : (0 : ℝ) ≤ 2 * ℓ := by positivity
  nlinarith [sq_nonneg (σTE ℓ), sq_nonneg (σTM ℓ)]

/-- The maximum over `ℓ > L` of `max(σ^TE_ℓ, σ^TM_ℓ)²` exists, because the singular values are
positive and tend to zero (`thm:InterpolationError`, step Cut-Off; here the decay is taken from
the finiteness of `S_L`, `lem:TailSumFinite`). -/
theorem tailMax_attained (hTE : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hTM : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    (L : ℕ) (hfin : Summable fun ℓ : {ℓ : ℕ // L < ℓ} => tailTerm σTE σTM ℓ) :
    ∃ ℓ₀ : {ℓ : ℕ // L < ℓ}, ∀ ℓ : {ℓ : ℕ // L < ℓ},
      max (σTE ℓ) (σTM ℓ) ^ 2 ≤ max (σTE ℓ₀) (σTM ℓ₀) ^ 2 := by
  set g : {ℓ : ℕ // L < ℓ} → ℝ := fun ℓ => max (σTE ℓ) (σTM ℓ) ^ 2
  have hg : ∀ ℓ : {ℓ : ℕ // L < ℓ}, g ℓ ≤ tailTerm σTE σTM ℓ := fun ℓ =>
    maxSq_le_tailTerm hTE hTM ℓ (by have := ℓ.2; omega)
  let ℓ₁ : {ℓ : ℕ // L < ℓ} := ⟨L + 1, by omega⟩
  have hε : 0 < g ℓ₁ := by
    have := hTE (L + 1) (by omega)
    exact pow_pos (lt_max_of_lt_left this) 2
  -- Only finitely many terms of the convergent series `S_L²` are at least `g ℓ₁`.
  have hev := hfin.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_cofinite] at hev
  set A : Set {ℓ : ℕ // L < ℓ} := {ℓ | g ℓ₁ ≤ g ℓ}
  have hA : A.Finite := hev.subset fun ℓ hℓ => by
    change g ℓ₁ ≤ g ℓ at hℓ
    change ¬ tailTerm σTE σTM ℓ < g ℓ₁
    exact not_lt.2 (hℓ.trans (hg ℓ))
  obtain ⟨ℓ₀, hℓ₀A, hmax⟩ := Set.exists_max_image A g hA ⟨ℓ₁, show g ℓ₁ ≤ g ℓ₁ from le_rfl⟩
  refine ⟨ℓ₀, fun ℓ => ?_⟩
  by_cases h : ℓ ∈ A
  · exact hmax ℓ h
  · change ¬ g ℓ₁ ≤ g ℓ at h
    change g ℓ₁ ≤ g ℓ₀ at hℓ₀A
    exact (not_le.1 h).le.trans hℓ₀A

/-- `eq:MaximumBelowTail`: `max_{ℓ > L} max(σ^TE_ℓ, σ^TM_ℓ)² ≤ S_L²`. -/
theorem tailMax_le (hTE : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hTM : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    (L : ℕ) (hfin : Summable fun ℓ : {ℓ : ℕ // L < ℓ} => tailTerm σTE σTM ℓ) :
    tailMax σTE σTM L ≤ tailSumSq σTE σTM L := by
  have : Nonempty {ℓ : ℕ // L < ℓ} := ⟨⟨L + 1, by omega⟩⟩
  refine ciSup_le fun ℓ => (maxSq_le_tailTerm hTE hTM ℓ (by have := ℓ.2; omega)).trans ?_
  exact hfin.le_tsum ℓ fun j _ => by
    have h1 := hTE j (by have := j.2; omega)
    unfold tailTerm; positivity

theorem le_tailMax (hTE : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hTM : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    (L : ℕ) (hfin : Summable fun ℓ : {ℓ : ℕ // L < ℓ} => tailTerm σTE σTM ℓ)
    (ℓ : {ℓ : ℕ // L < ℓ}) : max (σTE ℓ) (σTM ℓ) ^ 2 ≤ tailMax σTE σTM L := by
  obtain ⟨ℓ₀, h⟩ := tailMax_attained hTE hTM L hfin
  exact le_ciSup ⟨_, Set.forall_mem_range.2 h⟩ ℓ

theorem tailSum_sq (L : ℕ) :
    tailSum σTE σTM L ^ 2 = tailSumSq σTE σTM L := by
  unfold tailSum
  refine Real.sq_sqrt (tsum_nonneg fun j => ?_)
  unfold tailTerm; positivity

/-- Parseval for a series in an orthonormal family: if `x = ∑ a_i e_i` in `H` with `(e_i)`
orthonormal, then `‖x‖² = ∑ |a_i|²`. -/
theorem hasSum_norm_sq {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ι → H) (he : Orthonormal ℂ e) (a : ι → ℂ) (x : H)
    (h : HasSum (fun i => a i • e i) x) : HasSum (fun i => ‖a i‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  -- The coefficient of `x` along `e_j` is `a_j`.
  have hcoef : ∀ j, inner ℂ (e j) x = a j := by
    intro j
    have h1 := (innerSL ℂ (e j)).hasSum h
    have h2 : (fun i => innerSL ℂ (e j) (a i • e i)) = fun i => if i = j then a j else 0 := by
      funext i
      rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp he j i]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [h2] at h1
    exact h1.unique (hasSum_ite_eq j (a j))
  -- `⟪x, x⟫ = ∑ a_i conj(a_i)`.
  have h3 := (innerSL ℂ x).hasSum h
  have h4 : (fun i => innerSL ℂ x (a i • e i)) = fun i => ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
    funext i
    rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm, hcoef, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h5 : innerSL ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h4, h5] at h3
  exact Complex.hasSum_ofReal.mp h3

/-- The step Cut-Off of `thm:InterpolationError` (`eq:CutOffBound`): if `y = ∑_{μ, ℓ(μ) > L}
σ_μ x_μ e_μ` with `(e_μ)` orthonormal, `σ_μ² ≤ M` for `ℓ(μ) > L` and `∑_μ |x_μ|² ≤ 1`, then
`‖y‖² = ∑_{ℓ(μ) > L} σ_μ² |x_μ|² ≤ M`. -/
theorem cutOff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : Mode → H) (he : Orthonormal ℂ e) (σ : Mode → ℝ) (x : Mode → ℂ) (L : ℕ) (M : ℝ)
    (hσ : ∀ μ : Mode, L < μ.ℓ → σ μ ^ 2 ≤ M) (hM0 : 0 ≤ M)
    (hx : Summable fun μ => ‖x μ‖ ^ 2) (hx1 : ∑' μ, ‖x μ‖ ^ 2 ≤ 1) (y : H)
    (h : HasSum (fun μ : {μ : Mode // L < μ.ℓ} => ((σ μ.1 : ℂ) * x μ.1) • e μ.1) y) :
    ‖y‖ ^ 2 ≤ M := by
  -- Orthonormality of `(e_μ)` gives `‖y‖² = ∑ σ_μ² |x_μ|²`.
  have hpars := hasSum_norm_sq (fun μ : {μ : Mode // L < μ.ℓ} => e μ.1)
    (he.comp _ Subtype.val_injective) _ _ h
  have hsub : Summable fun μ : {μ : Mode // L < μ.ℓ} => ‖x μ.1‖ ^ 2 := hx.subtype _
  calc ‖y‖ ^ 2 = ∑' μ : {μ : Mode // L < μ.ℓ}, ‖(σ μ.1 : ℂ) * x μ.1‖ ^ 2 :=
        hpars.tsum_eq.symm
    _ ≤ ∑' μ : {μ : Mode // L < μ.ℓ}, M * ‖x μ.1‖ ^ 2 := by
        refine hpars.summable.tsum_le_tsum (fun μ => ?_) (hsub.mul_left M)
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (hσ μ.1 μ.2) (sq_nonneg _)
    _ = M * ∑' μ : {μ : Mode // L < μ.ℓ}, ‖x μ.1‖ ^ 2 := tsum_mul_left
    _ ≤ M * ∑' μ : Mode, ‖x μ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hM0
        exact hx.tsum_subtype_le (fun μ => ‖x μ‖ ^ 2) {μ | L < μ.ℓ} (fun _ => sq_nonneg _)
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx1 hM0
    _ = M := mul_one M

end InterpError

/-- **Theorem (Interpolation Error)**, `thm:InterpolationError` (`eq:InterpolationError`).
For a current density `J` in the unit ball, `F = T J` and every band limit `L ≥ 1`, the far
field `F` is a continuous tangential field, and for every continuous tangential field `c`
representing `F`,
  `‖F - I_L F‖² ≤ max_{ℓ > L} max(σ^TE_ℓ, σ^TM_ℓ)² + S_L² ≤ 2 S_L²`. -/
theorem interpolationError
    {E H C : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup C] [Module ℂ C]
    (T : E →L[ℂ] H) (σTE σTM : ℕ → ℝ) (vTE vTM : ℕ → ℤ → E) (Φ Ψ : ℕ → ℤ → H)
    (emb : C →ₗ[ℂ] H)
    (ev : C → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℂ (Fin 3))
    (V : ℕ → Submodule ℂ H) [∀ L, (V L).HasOrthogonalProjection]
    (I : ℕ → C →ₗ[ℂ] H) (Q : ℕ → ℕ)
    (p : ∀ L, Fin (Q L) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (w : ∀ L, Fin (Q L) → ℝ)
    -- `thm:FFSingularValues`: the singular values are positive
    (hσTE : ∀ ℓ, 1 ≤ ℓ → 0 < σTE ℓ) (hσTM : ∀ ℓ, 1 ≤ ℓ → 0 < σTM ℓ)
    -- `thm:FFSingularValues`: the right singular vectors are orthonormal
    (hv : Orthonormal ℂ (Mode.sel vTE vTM))
    -- `eq:VSHBasisFact` (`lem:vsh_orthonormal`): `Φ_{ℓm}`, `Ψ_{ℓm}` are orthonormal
    (hu : Orthonormal ℂ (Mode.sel Φ Ψ))
    -- `lem:TailSumFinite`: `S_L` is finite
    (hfin : ∀ L, Summable fun ℓ : {ℓ : ℕ // L < ℓ} => tailTerm σTE σTM ℓ)
    -- `rem:TailExpansion` (first statement of `eq:TailRepresentation`), with the coefficients
    -- `x_{ℓm} = ⟨J, v^TE_{ℓm}⟩`, `y_{ℓm} = ⟨J, v^TM_{ℓm}⟩` of `eq:FarField_coefficients`
    (htail : ∀ J : E, ‖J‖ ≤ 1 → ∀ L, 1 ≤ L →
      HasSum (fun μ : {μ : Mode // L < μ.ℓ} =>
          (((Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) μ.1 : ℝ) : ℂ) *
            inner ℂ (Mode.sel vTE vTM μ.1) J) • Mode.sel Φ Ψ μ.1)
        (T J - (V L).starProjection (T J)))
    -- `lem:TailPointwise` with `L = 0`: `F = F_{>0}` is a continuous tangential field
    (hcont : ∀ J : E, ‖J‖ ≤ 1 → ∃ c : C, emb c = T J)
    -- `lem:TailPointwise` with `L ≥ 1`: `F_{>L}` is a continuous tangential field with
    -- `|F_{>L}(r̂)|² ≤ S_L² / (4π)` (`eq:TailPointwise`)
    (hpt : ∀ J : E, ‖J‖ ≤ 1 → ∀ L, 1 ≤ L → ∃ c : C,
      emb c = T J - (V L).starProjection (T J) ∧
        ∀ r, ‖ev c r‖ ^ 2 ≤ tailSum σTE σTM L ^ 2 / (4 * Real.pi))
    -- `lem:InterpolationProjection` (`eq:InterpolationProjection`): `I_L G ∈ V_L`
    (hrange : ∀ L, 1 ≤ L → ∀ c : C, I L c ∈ V L)
    -- `thm:SphereInterpolation`: `I_L` leaves band-limited fields unchanged
    (hrepro : ∀ L, 1 ≤ L → ∀ c : C, emb c ∈ V L → I L c = emb c)
    -- `lem:SpherePointsProperties` (`eq:SphereWeightsSum`): positive weights with sum `4π`
    (hw : ∀ L, 1 ≤ L → ∀ q, 0 < w L q)
    (hwsum : ∀ L, 1 ≤ L → ∑ q, w L q = 4 * Real.pi)
    -- `lem:AliasingBound` (`eq:AliasingBound`)
    (halias : ∀ L, 1 ≤ L → ∀ c : C, ‖I L c‖ ^ 2 ≤ ∑ q, w L q * ‖ev c (p L q)‖ ^ 2)
    (J : E) (hJ : ‖J‖ ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    (∃ c : C, emb c = T J) ∧
    ∀ c : C, emb c = T J →
      ‖T J - I L c‖ ^ 2 ≤ tailMax σTE σTM L + tailSum σTE σTM L ^ 2 ∧
      tailMax σTE σTM L + tailSum σTE σTM L ^ 2 ≤ 2 * tailSum σTE σTM L ^ 2 := by
  open InterpError in
  refine ⟨hcont J hJ, fun cF hcF => ?_⟩
  set F := T J
  set P := (V L).starProjection F
  set S := tailSum σTE σTM L
  set M := tailMax σTE σTM L
  -- Pythagorean Theorem.
  obtain ⟨cT, hcT, hptT⟩ := hpt J hJ L hL
  have hlow : emb (cF - cT) = P := by rw [map_sub, hcF, hcT]; abel
  have hlowI : I L (cF - cT) = P := by
    rw [hrepro L hL _ (by rw [hlow]; exact (V L).starProjection_apply_mem F), hlow]
  have hsplit : F - I L cF = (F - P) - I L cT := by
    have : I L cF = I L (cF - cT) + I L cT := by rw [← map_add, sub_add_cancel]
    rw [this, hlowI]; abel
  have horth : inner ℂ (F - P) (I L cT) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hrange L hL cT)
      ((V L).sub_starProjection_mem_orthogonal F)
  have hdec : ‖F - I L cF‖ ^ 2 = ‖F - P‖ ^ 2 + ‖I L cT‖ ^ 2 := by
    rw [hsplit, @norm_sub_sq ℂ, horth]; simp
  -- Cut-Off: `‖F_{>L}‖² = ∑_{ℓ>L,m} σ² |x_{ℓm}|² ≤ max_{ℓ>L} max(σ^TE_ℓ, σ^TM_ℓ)²`.
  have hσle : ∀ μ : Mode, L < μ.ℓ →
      Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) μ ^ 2 ≤ M := by
    rintro ⟨s, ℓ, m, h1, h2, h3⟩ hμ
    have hle : max (σTE ℓ) (σTM ℓ) ^ 2 ≤ M := le_tailMax hσTE hσTM L (hfin L) ⟨ℓ, hμ⟩
    cases s
    · exact le_trans (pow_le_pow_left₀ (hσTE ℓ h1).le (le_max_left _ _) 2) hle
    · exact le_trans (pow_le_pow_left₀ (hσTM ℓ h1).le (le_max_right _ _) 2) hle
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hσle ⟨.TE, L + 1, 0, by omega, by omega, by omega⟩
    (by show L < L + 1; omega))
  -- Bessel's inequality (second statement of `eq:TailRepresentation`).
  have hBessel : ∑' μ, ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2 ≤ 1 :=
    (hv.tsum_inner_products_le J).trans (pow_le_one₀ (norm_nonneg _) hJ)
  have hcut : ‖F - P‖ ^ 2 ≤ M :=
    cutOff _ hu _ _ L M hσle hM0 (hv.inner_products_summable J) hBessel _ (htail J hJ L hL)
  -- Aliasing: `‖I_L F_{>L}‖² ≤ ∑_q w_q |F_{>L}(p̂_q)|² ≤ S_L²`.
  have hal : ‖I L cT‖ ^ 2 ≤ S ^ 2 := by
    calc ‖I L cT‖ ^ 2 ≤ ∑ q, w L q * ‖ev cT (p L q)‖ ^ 2 := halias L hL cT
      _ ≤ ∑ q, w L q * (S ^ 2 / (4 * Real.pi)) :=
          Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hptT _) (hw L hL q).le
      _ = (∑ q, w L q) * (S ^ 2 / (4 * Real.pi)) := (Finset.sum_mul _ _ _).symm
      _ = S ^ 2 := by rw [hwsum L hL]; field_simp
  -- Conclusion, with `eq:MaximumBelowTail`.
  have hmax : M ≤ S ^ 2 := by
    rw [tailSum_sq L]; exact tailMax_le hσTE hσTM L (hfin L)
  refine ⟨?_, ?_⟩
  · rw [hdec]; linarith
  · linarith

end Thesis
