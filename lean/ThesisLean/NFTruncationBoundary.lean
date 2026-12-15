/-
Lemma (Error of the Linear Truncation), proofs/18_EffectiveExponentNF.tex,
label `lem:NFTruncationError`.

Let `R ∈ ℝ` with `R ≥ a`, let `s ∈ {TE, TM}` be such that `σ^s_ℓ(R)` tends to zero as
`ℓ → ∞`, and let `D^s_R` be the multipole dictionary of type `s` on `S_R` (`def:NFDictionary`).
Let the largest singular value `σ_max` and the polynomial `π` be
  `σ_max = max_{ℓ ∈ ℕ} σ^s_ℓ(R)`,   `π(M) = M + ⌈σ_max⌉`  for `M ∈ ℕ`,  (`eq:NFTruncationPolynomial`)
and let `L, M ∈ ℕ` with `L (L + 2) ≤ M`.  Then
  `ε^π_{K^s_R, D^s_R}(M) ≤ max_{ℓ > L} σ^s_ℓ(R)`.                         (`eq:NFTruncationRate`)

Corollary (Optimality of the Multipoles on the Source Boundary), same file,
label `cor:EffectiveExponentNFBoundary`.

Let `R = a`, let `K^TE_a` be the TE near-field class on `S_a` and `D^TE_a` the multipole
dictionary of type TE on `S_a`.  Then
  `γ*(K^TE_a) = γ_eff(K^TE_a, D^TE_a) = 3/4`,                          (`eq:NFBoundaryOptimality`)
so `K^TE_a` is optimally representable by `D^TE_a` (`def:optimal_dictionary`).

Setting.  `H` is a complex inner product space (the field space `F` on `S_R`).  The index set
`Λ = {(ℓ, m) ∈ ℕ × ℤ : ℓ ≥ 1, |m| ≤ ℓ}` is the type `NFTruncationBoundary.Lam`.  The singular
values `σ^s_ℓ(R)` are an arbitrary function `σ : ℕ → ℝ` (only `ℓ ≥ 1` is used), and the left
singular vectors `u^s_{ℓm}` are an arbitrary family `u : Λ → H`.
* `def:NearFieldClasses` / `eq:NFClassElement`: the near-field class `K^s_R` is the set of the
  sums `f = ∑_{(ℓ,m) ∈ Λ} σ_ℓ x_{ℓm} u_{ℓm}` (convergent in `H`) with `∑ |x_{ℓm}|² ≤ 1`
  (`NFTruncationBoundary.nfClass`).
* `def:NFDictionary`: the multipole dictionary is `φ_i = u_{e(i)}` for a bijection
  `e : ℕ ≃ Λ` whose degree `(e i).ℓ` is monotone in `i` ("ordered by increasing degree, in a
  fixed arrangement of the orders within one degree").  The Lean index `i ∈ ℕ = {0, 1, …}`
  corresponds to the thesis index `i + 1 ∈ ℕ = {1, 2, …}`.
* `def:effective_exponent`: the error `ε^π_{C,D}(M)` (`NFTruncationBoundary.effError`, a
  value in `[0, ∞]`, the infimum of the empty set being `∞`) and the effective best `M`-term
  approximation rate `γ_eff(C, D)` (`NFTruncationBoundary.effExp`, a value in `[0, ∞]`).
  A polynomial is an element of `Polynomial ℝ`, evaluated at `M`.  The condition
  `ε^π_{C,D}(M) ∈ O(M^(-γ))` is that of `def:asymptotic_notation`: there are `K, M₀ > 0`
  with `ε^π_{C,D}(M) ≤ K M^(-γ)` for all `M > M₀`.
* `def:optimal_dictionary`: `C` nonempty and compact and `γ_eff(C, D) = γ*(C)`, with the
  optimal exponent `γ*` of `def:CodeLength` from `ThesisLean/CodeLength.lean`.

Hypotheses of the lemma (results of the thesis that are not formalized in Lean):
* `hσ`: `σ_ℓ ≥ 0` (by `eq:NF_sv_TE`, `eq:NF_sv_TM` of `thm:NFSingularValues`; the positivity
  is also `lem:NFSingularValuesPositive`);
* `hu`: the left singular vectors `u_{ℓm}` are orthonormal (`rem:NFLeftSingularOrthonormal`,
  from `lem:MultipoleNorms`);
* `hlim`: `σ_ℓ → 0` (the assumption of the lemma).
The existence of both maxima (first sentence of the proof), the part of
`rem:NFDictionaryCount` that is used (an element of degree at most `L` has index at most
`L(L+2)`), admissibility, and the error bound `eq:NF_truncation_error` are proved.  The
counting uses `Thesis.degreeSum` (`lem:NFClassDegreeSum`).

Hypotheses of the corollary:
* `hcompact`: `K^TE_a` is compact (`thm:OptimalExponentNF` (ii));
* `hchain`: for every `η > 0`, `3/4 + η ≥ γ*(K^TE_a) ≥ γ_eff(K^TE_a, D^TE_a) ≥ 3/4`
  (`eq:EffectiveExponentNF_boundary` of `thm:EffectiveExponentNFBoundary`, which contains
  `thm:effexp_le_optexp`).
The argument from these bounds to the equalities `eq:NFBoundaryOptimality` and to the
optimal representability is proved.

The definitions are in the namespace `Thesis.NFTruncationBoundary`.
-/
import ThesisLean.CodeLength
import ThesisLean.DegreeSum

open Filter Topology Finset
open scoped ENNReal

namespace Thesis

namespace NFTruncationBoundary

/-! ### Effective best `M`-term approximation (`def:effective_exponent`) -/

section Effective

variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The linear combination `∑_{i ∈ I} c_i φ_i` is admissible: `I` has `M` elements, every
index is at most `π(M)` (the Lean index `i` is the thesis index `i + 1`), and every
coefficient has absolute value at most `π(M)`. -/
def Admissible (π : Polynomial ℝ) (M : ℕ) (I : Finset ℕ) (c : ℕ → 𝕜) : Prop :=
  I.card = M ∧ (∀ i ∈ I, (i : ℝ) + 1 ≤ π.eval (M : ℝ)) ∧ ∀ i ∈ I, ‖c i‖ ≤ π.eval (M : ℝ)

/-- The largest error of the best admissible linear combinations `ε^π_{C,D}(M)`
(`eq:EffectiveError`), in `[0, ∞]`. -/
noncomputable def effError (C : Set H) (φ : ℕ → H) (π : Polynomial ℝ) (M : ℕ) : ℝ≥0∞ :=
  ⨆ f ∈ C, ⨅ (I : Finset ℕ) (c : ℕ → 𝕜) (_ : Admissible 𝕜 π M I c),
    ‖f - ∑ i ∈ I, c i • φ i‖ₑ

/-- `ε^π_{C,D}(M) ∈ O(M^(-γ))` as `M → ∞` (`def:asymptotic_notation`). -/
def EffRate (C : Set H) (φ : ℕ → H) (π : Polynomial ℝ) (γ : ℝ) : Prop :=
  ∃ K > 0, ∃ M₀ > 0, ∀ M : ℕ, M₀ < (M : ℝ) →
    effError 𝕜 C φ π M ≤ ENNReal.ofReal (K * (M : ℝ) ^ (-γ))

/-- The effective best `M`-term approximation rate `γ_eff(C, D)` (`eq:effective_exponent`),
in `[0, ∞]`. -/
noncomputable def effExp (C : Set H) (φ : ℕ → H) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {γ : ℝ | 0 ≤ γ ∧ ∃ π : Polynomial ℝ, EffRate 𝕜 C φ π γ})

/-- `C` is optimally representable by `D` (`def:optimal_dictionary`). -/
def OptimallyRepresentable (C : Set H) (φ : ℕ → H) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ effExp 𝕜 C φ = optExp C

end Effective

/-! ### Near-field classes and multipole dictionaries -/

/-- The index set `Λ = {(ℓ, m) : ℓ ≥ 1, |m| ≤ ℓ}`. -/
def Lam : Type := {p : Σ _ : ℕ, ℤ // 1 ≤ p.1 ∧ |p.2| ≤ p.1}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The near-field class `K^s_R` (`def:NearFieldClasses`), written as in `eq:NFClassElement`:
the sums `∑ σ_ℓ x_{ℓm} u_{ℓm}` with `∑ |x_{ℓm}|² ≤ 1`. -/
def nfClass (σ : ℕ → ℝ) (u : Lam → H) : Set H :=
  {f | ∃ x : Lam → ℂ, Summable (fun p => ‖x p‖ ^ 2) ∧ ∑' p, ‖x p‖ ^ 2 ≤ 1 ∧
    HasSum (fun p => ((σ p.1.1 : ℂ) * x p) • u p) f}

/-- `φ` is the multipole dictionary of the family `u` (`def:NFDictionary`) with the
arrangement `e`: every `u_{ℓm}` appears exactly once, ordered by increasing degree. -/
def IsNFDictionary (u : Lam → H) (e : ℕ ≃ Lam) (φ : ℕ → H) : Prop :=
  (∀ i, φ i = u (e i)) ∧ Monotone fun i => (e i).1.1

/-- The polynomial `π(M) = M + ⌈σ_max⌉` of `eq:NFTruncationPolynomial`. -/
noncomputable def truncPoly (σmax : ℝ) : Polynomial ℝ :=
  Polynomial.X + Polynomial.C ((⌈σmax⌉ : ℤ) : ℝ)

/-- The part of `rem:NFDictionaryCount` that is used: an element of the dictionary of degree
at most `L` is among the first `L (L + 2)` elements (Lean index `< L (L + 2)`). -/
theorem index_lt_of_degree_le {e : ℕ ≃ Lam} (he : Monotone fun i => (e i).1.1) {L i : ℕ}
    (hi : (e i).1.1 ≤ L) : i < L * (L + 2) := by
  -- The elements with indices `0, …, i` have degree at most `L`, so they are distinct
  -- pairs in `degreePairs L`, which has `L (L + 2)` elements.
  have hcard : (range (i + 1)).card ≤ (degreePairs L).card := by
    refine card_le_card_of_injOn (fun j => (e j).1) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdeg : (e j).1.1 ≤ L := (he hji).trans hi
      have hmem := (mem_degreePairs L (e j).1.1 (e j).1.2).mpr ⟨⟨(e j).2.1, hdeg⟩, (e j).2.2⟩
      simpa using hmem
    · exact e.injective (Subtype.ext h)
  obtain ⟨h1, h2, h3⟩ := degreeSum L
  rw [card_range, h1, h2, h3] at hcard
  omega

/-- The maxima of `eq:NFTruncationPolynomial` and `eq:NFTruncationRate` exist: for every
`L ∈ ℕ₀`, `{σ_ℓ : ℓ > L}` has a greatest element, attained at some `ℓ₀ > L`. -/
theorem exists_isGreatest_tail (σ : ℕ → ℝ) (hσ : ∀ ℓ, 0 ≤ σ ℓ)
    (hlim : Tendsto σ atTop (𝓝 0)) (L : ℕ) :
    ∃ ℓ₀, L < ℓ₀ ∧ IsGreatest (σ '' Set.Ioi L) (σ ℓ₀) := by
  by_cases hpos : ∃ ℓ₁, L < ℓ₁ ∧ 0 < σ ℓ₁
  · obtain ⟨ℓ₁, hℓ₁, hσ₁⟩ := hpos
    -- Eventually `σ_ℓ < σ_{ℓ₁}`; the maximum over the finitely many other degrees is the maximum.
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hσ₁))
    obtain ⟨ℓ₀, hℓ₀, hmax⟩ := (Icc (L + 1) (max N ℓ₁)).exists_max_image σ
      ⟨ℓ₁, mem_Icc.mpr ⟨hℓ₁, le_max_right _ _⟩⟩
    have hℓ₀L : L < ℓ₀ := (mem_Icc.mp hℓ₀).1
    refine ⟨ℓ₀, hℓ₀L, ⟨ℓ₀, hℓ₀L, rfl⟩, ?_⟩
    rintro _ ⟨ℓ, hℓ, rfl⟩
    by_cases hle : ℓ ≤ max N ℓ₁
    · exact hmax ℓ (mem_Icc.mpr ⟨hℓ, hle⟩)
    · exact ((hN ℓ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (not_le.mp hle))))).le.trans
        (hmax ℓ₁ (mem_Icc.mpr ⟨hℓ₁, le_max_right _ _⟩))
  · -- All `σ_ℓ` with `ℓ > L` vanish.
    push Not at hpos
    refine ⟨L + 1, by omega, ⟨L + 1, by simp, rfl⟩, ?_⟩
    rintro _ ⟨ℓ, hℓ, rfl⟩
    exact (hpos ℓ hℓ).trans (hσ _)

end NFTruncationBoundary

open NFTruncationBoundary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Lemma (Error of the Linear Truncation)**, `lem:NFTruncationError`.
Both maxima exist, and `ε^π_{K^s_R, D^s_R}(M) ≤ max_{ℓ > L} σ^s_ℓ(R)` (`eq:NFTruncationRate`)
for `π(M) = M + ⌈σ_max⌉`.  Here `σ_max` and `τ = max_{ℓ > L} σ_ℓ` are the greatest elements of
`{σ_ℓ : ℓ ≥ 1}` and `{σ_ℓ : ℓ > L}`. -/
theorem nfTruncationError (σ : ℕ → ℝ) (hσ : ∀ ℓ, 0 ≤ σ ℓ) (hlim : Tendsto σ atTop (𝓝 0))
    (u : Lam → H) (hu : Orthonormal ℂ u) (e : ℕ ≃ Lam) (φ : ℕ → H)
    (hφ : IsNFDictionary u e φ) (L M : ℕ) (hLM : L * (L + 2) ≤ M) :
    (∃ σmax, IsGreatest (σ '' Set.Ioi 0) σmax) ∧ (∃ τ, IsGreatest (σ '' Set.Ioi L) τ) ∧
    ∀ σmax τ, IsGreatest (σ '' Set.Ioi 0) σmax → IsGreatest (σ '' Set.Ioi L) τ →
      effError ℂ (nfClass σ u) φ (truncPoly σmax) M ≤ ENNReal.ofReal τ := by
  -- Both maxima exist.
  refine ⟨?_, ?_, fun σmax τ hσmax hτ => ?_⟩
  · obtain ⟨ℓ₀, -, h⟩ := exists_isGreatest_tail σ hσ hlim 0
    exact ⟨_, h⟩
  · obtain ⟨ℓ₀, -, h⟩ := exists_isGreatest_tail σ hσ hlim L
    exact ⟨_, h⟩
  have hσmax0 : 0 ≤ σmax := (hσ 1).trans (hσmax.2 ⟨1, by simp, rfl⟩)
  have hπ : (truncPoly σmax).eval (M : ℝ) = M + ⌈σmax⌉ := by simp [truncPoly]
  have hceil : σmax ≤ (⌈σmax⌉ : ℝ) := Int.le_ceil σmax
  refine iSup₂_le fun f hf => ?_
  obtain ⟨x, hxs, hx1, hfx⟩ := hf
  -- Every coefficient satisfies `|x_{ℓm}| ≤ 1`.
  have hxle : ∀ p, ‖x p‖ ≤ 1 := fun p => by
    have h : ‖x p‖ ^ 2 ≤ 1 := (hxs.le_tsum p fun _ _ => by positivity).trans hx1
    nlinarith [norm_nonneg (x p)]
  set a : Lam → ℂ := fun p => (σ p.1.1 : ℂ) * x p with ha
  have hnorma : ∀ p, ‖a p‖ = σ p.1.1 * ‖x p‖ := fun p => by
    simp [ha, Complex.norm_real, abs_of_nonneg (hσ _)]
  -- Admissibility: `I = {1, …, M}` (Lean: `range M`) and the coefficients
  -- `c_i = σ_ℓ x_{ℓm}` for degree `ℓ ≤ L` and `c_i = 0` otherwise (`eq:NFTruncationCoefficients`).
  set c : ℕ → ℂ := fun i => if (e i).1.1 ≤ L then a (e i) else 0 with hc
  have hadm : Admissible ℂ (truncPoly σmax) M (range M) c := by
    refine ⟨card_range M, fun i hi => ?_, fun i _ => ?_⟩
    · have hiM : (i : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hi
      rw [hπ]
      linarith
    · have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      rw [hπ]
      simp only [hc]
      split_ifs
      · rw [hnorma]
        have h1 : σ (e i).1.1 * ‖x (e i)‖ ≤ σ (e i).1.1 :=
          mul_le_of_le_one_right (hσ _) (hxle _)
        have h2 : σ (e i).1.1 ≤ σmax := hσmax.2 ⟨_, (e i).2.1, rfl⟩
        linarith
      · simp only [norm_zero]
        linarith
  -- Error: it suffices to bound `‖f - ∑_{i ∈ I} c_i φ_i‖`.
  refine iInf_le_of_le (range M) (iInf_le_of_le c (iInf_le_of_le hadm ?_))
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hτ0 : 0 ≤ τ := by
    obtain ⟨⟨ℓ, -, hℓ⟩, -⟩ := hτ
    rw [← hℓ]
    exact hσ ℓ
  -- The dictionary is orthonormal, and `f = ∑_i a_{e(i)} φ_i`.
  have hφeq : φ = u ∘ e := funext hφ.1
  have hφo : Orthonormal ℂ φ := hφeq ▸ hu.comp e e.injective
  have hfφ : HasSum (fun i => a (e i) • φ i) f := by
    have := (e.hasSum_iff (f := fun p => a p • u p)).mpr hfx
    simpa [hφeq, Function.comp_def] using this
  -- By `rem:NFDictionaryCount` and `L (L + 2) ≤ M`, `I` contains all indices of degree `≤ L`,
  -- so the linear combination is the linear truncation `f_L`.
  have hfin : HasSum (fun i => c i • φ i) (∑ i ∈ range M, c i • φ i) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have hc0 : c i = 0 := by
      simp only [hc]
      split_ifs with hdeg
      · exact absurd (mem_range.mpr ((index_lt_of_degree_le hφ.2 hdeg).trans_le hLM)) hi
      · rfl
    simp [hc0]
  -- `f - f_L` consists of the terms of degree larger than `L`.
  set b : ℕ → ℂ := fun i => a (e i) - c i with hb
  have hdiff : HasSum (fun i => b i • φ i) (f - ∑ i ∈ range M, c i • φ i) := by
    simpa [hb, sub_smul] using hfφ.sub hfin
  have hbnorm : ∀ i, ‖b i‖ ≤ τ * ‖x (e i)‖ := fun i => by
    simp only [hb, hc]
    split_ifs with hdeg
    · simp only [sub_self, norm_zero]
      positivity
    · rw [sub_zero, hnorma]
      exact mul_le_mul_of_nonneg_right (hτ.2 ⟨_, not_le.mp hdeg, rfl⟩) (norm_nonneg _)
  -- `eq:NF_truncation_error` for every partial sum, by orthonormality.
  have hpartial : ∀ F : Finset ℕ, ‖∑ i ∈ F, b i • φ i‖ ≤ τ := fun F => by
    have hsq : ‖∑ i ∈ F, b i • φ i‖ ^ 2 = ∑ i ∈ F, ‖b i‖ ^ 2 := by
      rw [← @inner_self_eq_norm_sq ℂ, hφo.inner_sum b b F, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re _
    have hx2 : ∑ i ∈ F, ‖x (e i)‖ ^ 2 ≤ 1 := by
      have h := hxs.sum_le_tsum (F.map e.toEmbedding) fun _ _ => by positivity
      rw [sum_map] at h
      exact h.trans hx1
    have hb2 : ∑ i ∈ F, ‖b i‖ ^ 2 ≤ τ ^ 2 := by
      calc ∑ i ∈ F, ‖b i‖ ^ 2 ≤ ∑ i ∈ F, τ ^ 2 * ‖x (e i)‖ ^ 2 :=
            sum_le_sum fun i _ => by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hbnorm i) 2
        _ = τ ^ 2 * ∑ i ∈ F, ‖x (e i)‖ ^ 2 := by rw [mul_sum]
        _ ≤ τ ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ = τ ^ 2 := mul_one _
    rw [← hsq] at hb2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hτ0 two_ne_zero).mp hb2
  -- The bound passes to the limit of the partial sums.
  have hmem : f - ∑ i ∈ range M, c i • φ i ∈ Metric.closedBall (0 : H) τ :=
    Metric.isClosed_closedBall.mem_of_tendsto hdiff
      (Eventually.of_forall fun F => mem_closedBall_zero_iff.mpr (hpartial F))
  exact mem_closedBall_zero_iff.mp hmem

/-- **Corollary (Optimality of the Multipoles on the Source Boundary)**,
`cor:EffectiveExponentNFBoundary` (`eq:NFBoundaryOptimality`): from the bounds
`eq:EffectiveExponentNF_boundary` for every `η > 0`, `γ*(K^TE_a) = γ_eff(K^TE_a, D^TE_a) = 3/4`,
and `K^TE_a` is optimally representable by `D^TE_a`.  Here `σ` and `u` are the singular values
`σ^TE_ℓ(a)` and the left singular vectors `u^TE_{ℓm}` on `S_a`. -/
theorem effectiveExponentNFBoundary (σ : ℕ → ℝ) (u : Lam → H) (e : ℕ ≃ Lam) (φ : ℕ → H)
    (_hφ : IsNFDictionary u e φ)
    (hcompact : IsCompact (nfClass σ u))
    (hchain : ∀ η : ℝ, 0 < η →
      optExp (nfClass σ u) ≤ ENNReal.ofReal (3 / 4 + η) ∧
      effExp ℂ (nfClass σ u) φ ≤ optExp (nfClass σ u) ∧
      ENNReal.ofReal (3 / 4) ≤ effExp ℂ (nfClass σ u) φ) :
    optExp (nfClass σ u) = ENNReal.ofReal (3 / 4) ∧
    effExp ℂ (nfClass σ u) φ = ENNReal.ofReal (3 / 4) ∧
    OptimallyRepresentable ℂ (nfClass σ u) φ := by
  set γopt := optExp (nfClass σ u)
  set γeff := effExp ℂ (nfClass σ u) φ
  -- `eq:NFBoundaryCorChain` with `η = 1`: `3/4 ≤ γ_eff ≤ γ* ≤ 7/4`, so `γ*` is finite.
  obtain ⟨hopt1, heo, hlow⟩ := hchain 1 one_pos
  have hfin : γopt ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hopt1
  -- If `γ* > 3/4`, then `η = (γ* - 3/4)/2 > 0` would give `γ* > 3/4 + η`.
  have hopt : γopt = ENNReal.ofReal (3 / 4) := by
    refine le_antisymm ?_ (hlow.trans heo)
    by_contra hgt
    rw [not_le] at hgt
    have ht : (3 / 4 : ℝ) < γopt.toReal := by
      have := (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hfin).mp hgt
      exact this
    set η := (γopt.toReal - 3 / 4) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    have hle := (hchain η hη0).1
    have : γopt.toReal ≤ 3 / 4 + η :=
      (ENNReal.toReal_le_of_le_ofReal (by linarith) hle)
    rw [hη] at this
    linarith
  -- Then `eq:NFBoundaryCorChain` gives `γ_eff = 3/4`.
  have heff : γeff = ENNReal.ofReal (3 / 4) := le_antisymm (heo.trans hopt.le) hlow
  -- `K^TE_a` is nonempty (it contains `0`, with `x = 0`) and compact.
  have hne : (nfClass σ u).Nonempty := ⟨0, fun _ => 0, by simp, by simp, by simp⟩
  exact ⟨hopt, heff, hne, hcompact, heff.trans hopt.symm⟩

end Thesis
