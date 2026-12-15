/-
Theorem (Effective Rate and Optimal Exponent), proofs/10b_EffectiveApproximation.tex,
label `thm:effexp_le_optexp`.

Let `C ⊆ H` be nonempty and compact, and let `D = (φ_i)_{i∈ℕ}` be a dictionary.  Then the
effective best `M`-term approximation rate of `C` in `D` is at most the optimal exponent of `C`,
  `γ_eff(C, D) ≤ γ*(C)`.                                                (`eq:effexp_le_optexp`)

Theorem (Effective Rate of the Far Fields and Optimality of the VSH),
proofs/11_EffectiveExponentFF.tex, label `thm:EffectiveExponentFF`.

Let `a, k, Z ∈ ℝ_{>0}`, let `FF(B_J)` be the set of far fields (`def:far_field_set`) and let
`D_VSH` be the VSH dictionary (`def:VSHDictionary`).  Then
  `γ_eff(FF(B_J), D_VSH) = ∞ = γ*(FF(B_J))`,                            (`eq:EffectiveExponentFF`)
and `FF(B_J)` is optimally representable by `D_VSH` (`def:optimal_dictionary`).

Definitions.  The error `ε^π_{C,D}(M)`, the condition `ε^π_{C,D}(M) ∈ O(M^{-γ})`, the rate
`γ_eff(C, D)` (`def:effective_exponent`) and the optimal representability
(`def:optimal_dictionary`) are `effError`, `EffRate`, `effExp` and `OptimallyRepresentable` of
`ThesisLean/NFTruncationBoundary.lean`; the code length `L(ε, C)` and the optimal exponent
`γ*(C)` (`def:CodeLength`) are `codeLength` and `optExp` of `ThesisLean/CodeLength.lean`.  The
Lean index `i ∈ ℕ = {0, 1, …}` of a dictionary is the thesis index `i + 1`.

`thm:effexp_le_optexp` (`Thesis.effExp_le_optExp`).  The thesis does not prove this theorem;
it cites Elbrächter et al. (2021), Theorem V.3.  The Lean proof has no hypotheses.  It is a
covering argument and not the encoding argument of the cited proof: if
`ε^π_{C,D}(M) ≤ K M^{-γ}` for `M > M₀` and `0 < γ' < γ`, then for `0 < ε < 1` and
`M = ⌈(8K/ε)^{1/γ}⌉ + ⌈M₀⌉ + 1`, every `f ∈ C` has an admissible linear combination `g` with
`‖f - g‖ < ε/4`.  `g` lies in the span `V_I` of the at most `M` dictionary elements with indices
in `I ⊆ {1, …, ⌊π(M)⌋}`, `|I| = M`, and `‖g‖ ≤ R + ε/4` with `R = max_{f∈C} ‖f‖`.  Rounding the
coordinates of `g` in an orthonormal basis of `V_I` to a grid of width `δ = ε/(4M)` gives a
net of `C` with error `ε/2` and at most `⌊π(M)⌋^M ((2N+1)²)^M` elements.  An internal covering
with error `ε` and `lem:CodeLengthUpper` (Lean `codeLengthUpper`) give
`L(ε, C) ≤ 3 M (log Y + 1)` with `Y` polynomial in `1/ε`, which is in `O(ε^{-1/γ'})`.  Hence
`γ' ≤ γ*(C)` for every `γ' < γ`.  The proof uses only that `C` is nonempty and bounded, and not
the bound `|c_i| ≤ π(M)` on the coefficients.  `H` is any inner product space over
`𝕜 ∈ {ℝ, ℂ}` (`RCLike 𝕜`); completeness is not needed.

`thm:EffectiveExponentFF` (`Thesis.effectiveExponentFF`).  Modelling as in
`ThesisLean/SingleIndexInterpError.lean`: the space of current densities `E` and the far-field
space `F` are complex inner product spaces (`F` complete), the far-field operator is
`T : E →L[ℂ] F`, `B_J` is `Metric.closedBall 0 1` and `FF(B_J) = T '' B_J`.  The modes
`(s, ℓ, m)` are the structure `Mode`, and `Mode.sel` turns the families `Φ_{ℓm}`, `Ψ_{ℓm}`
(normalized vector spherical harmonics), `v^TE_{ℓm}`, `v^TM_{ℓm}` (right singular vectors) and
`σ^TE_ℓ`, `σ^TM_ℓ` (singular values, `EffExpFF.sv`) into families on the modes.  The VSH
dictionary is `φ_i = Mode.sel Φ Ψ (e i)` for a bijection `e : ℕ ≃ Mode` whose degree
`(e i).ℓ` is monotone in `i` (`EffExpFF.IsVSHDictionary`).  The coefficients
`x_{ℓm} = ⟨J, v^TE_{ℓm}⟩`, `y_{ℓm} = ⟨J, v^TM_{ℓm}⟩` (`eq:FarField_coefficients`) are
`inner ℂ (v_μ) J`, and the double series over `ℓ, m` is an unconditional sum over the modes.
The truncation degree `L_M = max {L : 2L(L+2) ≤ M}` (`EffExpFF.truncDeg`) is taken over
`L ∈ ℕ₀`, so it is defined for every `M` (for `M ≥ 6` it is the `L_M ≥ 1` of the thesis).

Assumptions for `thm:EffectiveExponentFF` (cited literature and results of the thesis that are
not formalized in Lean):
* `hjJ`, `hJ`, `hD`: Olver et al. (10.47.3) `j_ℓ(x) = √(π/(2x)) J_{ℓ+1/2}(x)`, (10.14.4)
  `|J_ν(x)| ≤ (x/2)^ν / Γ(ν+1)` and (10.51.2) `j_ℓ'(x) = j_{ℓ-1}(x) - (ℓ+1)/x j_ℓ(x)` for
  `ℓ ≥ 1`, `x > 0`, the formulas behind `cor:FFSingularValuesGeometric`; `eq:xf_derivative` is
  obtained from (10.51.2) by the Lean form `besselRecurrence` of `lem:BesselRecurrence`;
* `hM`, `hN`: `lem:MultipoleNorms` (`eq:norm_M_reg`, `eq:norm_N_reg`);
* `hσTE`, `hσTM`, `hσ`: `thm:FFSingularValues`, `σ^TE_ℓ = k √Z ‖M^reg_ℓ‖`,
  `σ^TM_ℓ = k √Z ‖N^reg_ℓ‖` (`eq:FF_sv_TE`, `eq:FF_sv_TM`) and `σ^TE_ℓ, σ^TM_ℓ > 0`;
* `hu`: the `Φ_{ℓm}`, `Ψ_{ℓm}` are orthonormal (Colton and Kress, cited in step "Error";
  `lem:vsh_orthonormal`; only the orthonormality of the basis is used);
* `hRep`: `thm:FarFieldRepresentation`, `eq:FarFieldRepresentation` and `eq:Bessel_coefficients`;
* `hEntropy`, `hEll`: `cor:EllipsoidEntropy` and `lem:FarFieldRealEllipsoid`, the hypotheses
  of the Lean form `optimalExponentFF` of `thm:OptimalExponentFF`, stated for the real inner
  product space `H_∞^ℝ` underlying `F` (`InnerProductSpace.complexToReal`).
The following are used in their Lean form: `cor:FFSingularValuesGeometric`
(`ffSingularValuesGeometric`, with `q = 1/2`), `lem:BesselRecurrence` (`besselRecurrence`),
`lem:ExpBeatsPower` (`expBeatsPower_nat`, with `q = 1/2`, `c = 1/√2`), `thm:OptimalExponentFF`
(`optimalExponentFF`), `lem:NFClassDegreeSum` (`degreeSum`, for the counting), and the
existence of the maximum `σ_max` (`exists_isGreatest_tail`).  Proved here: the used part of
`rem:VSHDictionaryCount` (an element of degree at most `L` has index at most `2L(L+2)`),
`eq:FFTruncationSize`, the admissibility of `f_M`, the error bound `eq:FFTruncationError`
(every tail singular value is at most `C_{1/2} 2^{-(L_M+1)}`), `eq:FFTruncationDegree`,
`eq:FFErrorDecay`, `γ_eff = ∞`, the nonemptiness of `FF(B_J)` and the optimal
representability.
-/
import ThesisLean.NFTruncationBoundary
import ThesisLean.DecayAndFFExponent
import ThesisLean.SingleIndexInterpError
import ThesisLean.ExpBeatsPower
import ThesisLean.BesselRecurrence
import ThesisLean.CodeLengthCovering

open Filter Topology Finset
open scoped ENNReal

namespace Thesis

namespace EffExpFF

open NFTruncationBoundary

/-! ### The VSH dictionary (`def:VSHDictionary`, `rem:VSHDictionaryCount`) -/

/-- The singular value `σ^s_ℓ` of the far-field operator belonging to a mode `(s, ℓ, m)`. -/
def sv (σTE σTM : ℕ → ℝ) (μ : Mode) : ℝ :=
  Mode.sel (fun ℓ _ => σTE ℓ) (fun ℓ _ => σTM ℓ) μ

/-- `φ` is the VSH dictionary (`def:VSHDictionary`) with the arrangement `e`: every `Φ_{ℓm}`
and every `Ψ_{ℓm}` appears exactly once (`e` is a bijection onto the modes), ordered by
increasing degree.  The Lean index `i ∈ ℕ = {0, 1, …}` is the thesis index `i + 1`. -/
def IsVSHDictionary {F : Type*} (Φ Ψ : ℕ → ℤ → F) (e : ℕ ≃ Mode) (φ : ℕ → F) : Prop :=
  (∀ i, φ i = Mode.sel Φ Ψ (e i)) ∧ Monotone fun i => (e i).ℓ

/-- The part of `rem:VSHDictionaryCount` that is used: an element of the VSH dictionary of
degree at most `L` is among the first `2 L (L + 2)` elements (Lean index `< 2 L (L + 2)`). -/
theorem index_lt_of_degree_le {e : ℕ ≃ Mode} (he : Monotone fun i => (e i).ℓ) {L i : ℕ}
    (hi : (e i).ℓ ≤ L) : i < 2 * (L * (L + 2)) := by
  classical
  -- The elements with indices `0, …, i` have degree at most `L`; a mode is determined by its
  -- type (a Boolean) and the pair `(ℓ, m) ∈ degreePairs L`.
  have hcard : (range (i + 1)).card ≤ ((univ : Finset Bool) ×ˢ degreePairs L).card := by
    refine card_le_card_of_injOn
      (fun j => (decide ((e j).s = ModeType.TE), (⟨(e j).ℓ, (e j).m⟩ : Σ _ : ℕ, ℤ)))
      (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdeg : (e j).ℓ ≤ L := (he hji).trans hi
      have hmem := (mem_degreePairs L (e j).ℓ (e j).m).mpr
        ⟨⟨(e j).one_le, hdeg⟩, abs_le.mpr ⟨(e j).neg_le, (e j).le⟩⟩
      exact mem_product.mpr ⟨mem_univ _, hmem⟩
    · simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨hs, hℓ, hm⟩ := h
      refine e.injective (Mode.ext ?_ hℓ hm)
      revert hs
      cases (e j₁).s <;> cases (e j₂).s <;> simp
  obtain ⟨h1, h2, h3⟩ := degreeSum L
  rw [card_range, card_product, h1, h2, h3] at hcard
  simpa using hcard

/-! ### Error of the linear truncation -/

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Steps "Choice of the Approximation", "Admissibility" and "Error" of the proof of
`thm:EffectiveExponentFF`: if `σ_max` bounds all singular values, `τ ≥ 0` bounds those of degree
larger than `L` and `2 L (L + 2) ≤ M`, then `ε^π_{FF(B_J), D_VSH}(M) ≤ τ` for
`π(M) = M + ⌈σ_max⌉`. -/
theorem effError_le (T : E →L[ℂ] F) (σTE σTM : ℕ → ℝ) (vTE vTM : ℕ → ℤ → E)
    (Φ Ψ : ℕ → ℤ → F)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < σTE ℓ ∧ 0 < σTM ℓ)
    (hu : Orthonormal ℂ (Mode.sel Φ Ψ))
    (hRep : ∀ J : E,
      Summable (fun μ : Mode => ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2) ∧
      ∑' μ : Mode, ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2 ≤ ‖J‖ ^ 2 ∧
      HasSum (fun μ : Mode =>
        ((sv σTE σTM μ : ℂ) * inner ℂ (Mode.sel vTE vTM μ) J) • Mode.sel Φ Ψ μ) (T J))
    (e : ℕ ≃ Mode) (φ : ℕ → F) (hφ : IsVSHDictionary Φ Ψ e φ)
    {σmax : ℝ} (hσmax : ∀ μ : Mode, sv σTE σTM μ ≤ σmax)
    {τ : ℝ} (hτ0 : 0 ≤ τ) {L M : ℕ} (hτ : ∀ μ : Mode, L < μ.ℓ → sv σTE σTM μ ≤ τ)
    (hLM : 2 * (L * (L + 2)) ≤ M) :
    effError ℂ (T '' Metric.closedBall 0 1) φ (truncPoly σmax) M ≤ ENNReal.ofReal τ := by
  have hsv0 : ∀ μ, 0 ≤ sv σTE σTM μ := fun μ => by
    obtain ⟨s, ℓ, m, h1, -, -⟩ := μ
    cases s
    · exact (hσ ℓ h1).1.le
    · exact (hσ ℓ h1).2.le
  have hσmax0 : 0 ≤ σmax :=
    (hsv0 ⟨.TE, 1, 0, le_rfl, by omega, by omega⟩).trans (hσmax _)
  have hπ : (truncPoly σmax).eval (M : ℝ) = M + ⌈σmax⌉ := by simp [truncPoly]
  have hceil : σmax ≤ (⌈σmax⌉ : ℝ) := Int.le_ceil σmax
  refine iSup₂_le fun f hf => ?_
  obtain ⟨J, hJ, rfl⟩ := hf
  have hJ1 : ‖J‖ ≤ 1 := mem_closedBall_zero_iff.mp hJ
  -- `eq:FFElementExpansion`: the coefficients `x_{ℓm}`, `y_{ℓm}` of `thm:FarFieldRepresentation`
  set x : Mode → ℂ := fun μ => inner ℂ (Mode.sel vTE vTM μ) J with hxdef
  have hxs : Summable (fun μ => ‖x μ‖ ^ 2) := (hRep J).1
  have hx1 : ∑' μ, ‖x μ‖ ^ 2 ≤ 1 :=
    (hRep J).2.1.trans (by nlinarith [norm_nonneg J])
  set a : Mode → ℂ := fun μ => (sv σTE σTM μ : ℂ) * x μ with ha
  have hfx : HasSum (fun μ => a μ • Mode.sel Φ Ψ μ) (T J) := (hRep J).2.2
  -- Every coefficient satisfies `|x_{ℓm}|, |y_{ℓm}| ≤ 1`.
  have hxle : ∀ μ, ‖x μ‖ ≤ 1 := fun μ => by
    have h : ‖x μ‖ ^ 2 ≤ 1 := (hxs.le_tsum μ fun _ _ => by positivity).trans hx1
    nlinarith [norm_nonneg (x μ)]
  have hnorma : ∀ μ, ‖a μ‖ = sv σTE σTM μ * ‖x μ‖ := fun μ => by
    simp [ha, Complex.norm_real, abs_of_nonneg (hsv0 _)]
  -- Admissibility: `I = {1, …, M}` (Lean: `range M`) and the coefficients of `f_M`
  -- (`eq:FFTruncation`) for degree `ℓ ≤ L`, and `0` otherwise.
  set c : ℕ → ℂ := fun i => if (e i).ℓ ≤ L then a (e i) else 0 with hc
  have hadm : Admissible ℂ (truncPoly σmax) M (range M) c := by
    refine ⟨card_range M, fun i hi => ?_, fun i _ => ?_⟩
    · -- (b) search depth, `eq:FFSearchDepth`
      have hiM : (i : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hi
      rw [hπ]
      linarith
    · -- (c) size of the coefficients, `eq:FFAdmissibility`
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      rw [hπ]
      simp only [hc]
      split_ifs
      · rw [hnorma]
        have h1 : sv σTE σTM (e i) * ‖x (e i)‖ ≤ sv σTE σTM (e i) :=
          mul_le_of_le_one_right (hsv0 _) (hxle _)
        have h2 : sv σTE σTM (e i) ≤ σmax := hσmax _
        linarith
      · simp only [norm_zero]
        linarith
  -- Error: it suffices to bound `‖f - f_M‖`.
  refine iInf_le_of_le (range M) (iInf_le_of_le c (iInf_le_of_le hadm ?_))
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  -- The dictionary is orthonormal (Colton and Kress), and `f = ∑_i a_{e(i)} φ_i`.
  have hφeq : φ = Mode.sel Φ Ψ ∘ e := funext hφ.1
  have hφo : Orthonormal ℂ φ := hφeq ▸ hu.comp e e.injective
  have hfφ : HasSum (fun i => a (e i) • φ i) (T J) := by
    have := (e.hasSum_iff (f := fun μ => a μ • Mode.sel Φ Ψ μ)).mpr hfx
    simpa [hφeq, Function.comp_def] using this
  -- By `rem:VSHDictionaryCount` and `eq:FFTruncationSize`, `I` contains all indices of
  -- degree `≤ L`, so the linear combination is `f_M`.
  have hfin : HasSum (fun i => c i • φ i) (∑ i ∈ range M, c i • φ i) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    have hc0 : c i = 0 := by
      simp only [hc]
      split_ifs with hdeg
      · exact absurd (mem_range.mpr ((index_lt_of_degree_le hφ.2 hdeg).trans_le hLM)) hi
      · rfl
    simp [hc0]
  -- `f - f_M` consists of the terms of degree larger than `L`.
  set b : ℕ → ℂ := fun i => a (e i) - c i with hb
  have hdiff : HasSum (fun i => b i • φ i) (T J - ∑ i ∈ range M, c i • φ i) := by
    simpa [hb, sub_smul] using hfφ.sub hfin
  have hbnorm : ∀ i, ‖b i‖ ≤ τ * ‖x (e i)‖ := fun i => by
    simp only [hb, hc]
    split_ifs with hdeg
    · simp only [sub_self, norm_zero]
      positivity
    · rw [sub_zero, hnorma]
      exact mul_le_mul_of_nonneg_right (hτ _ (not_le.mp hdeg)) (norm_nonneg _)
  -- `eq:FFTruncationError` for every partial sum, by orthonormality.
  have hpartial : ∀ G : Finset ℕ, ‖∑ i ∈ G, b i • φ i‖ ≤ τ := fun G => by
    have hsq : ‖∑ i ∈ G, b i • φ i‖ ^ 2 = ∑ i ∈ G, ‖b i‖ ^ 2 := by
      rw [← @inner_self_eq_norm_sq ℂ, hφo.inner_sum b b G, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_re _
    have hx2 : ∑ i ∈ G, ‖x (e i)‖ ^ 2 ≤ 1 := by
      have h := hxs.sum_le_tsum (G.map e.toEmbedding) fun _ _ => by positivity
      rw [sum_map] at h
      exact h.trans hx1
    have hb2 : ∑ i ∈ G, ‖b i‖ ^ 2 ≤ τ ^ 2 := by
      calc ∑ i ∈ G, ‖b i‖ ^ 2 ≤ ∑ i ∈ G, τ ^ 2 * ‖x (e i)‖ ^ 2 :=
            sum_le_sum fun i _ => by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hbnorm i) 2
        _ = τ ^ 2 * ∑ i ∈ G, ‖x (e i)‖ ^ 2 := by rw [mul_sum]
        _ ≤ τ ^ 2 * 1 := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ = τ ^ 2 := mul_one _
    rw [← hsq] at hb2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hτ0 two_ne_zero).mp hb2
  -- The bound passes to the limit of the partial sums.
  have hmem : T J - ∑ i ∈ range M, c i • φ i ∈ Metric.closedBall (0 : F) τ :=
    Metric.isClosed_closedBall.mem_of_tendsto hdiff
      (Eventually.of_forall fun G => mem_closedBall_zero_iff.mpr (hpartial G))
  exact mem_closedBall_zero_iff.mp hmem

/-! ### Rate -/

/-- The truncation degree `L_M = max {L : 2 L (L + 2) ≤ M}` (`eq:FFTruncationDegreeDef`), the
maximum taken over `L ∈ ℕ₀` (for `M ≥ 6` it is at least `1`, as in the thesis). -/
def truncDeg (M : ℕ) : ℕ := Nat.findGreatest (fun L => 2 * (L * (L + 2)) ≤ M) M

/-- `eq:FFTruncationSize`: `2 L_M (L_M + 2) ≤ M`. -/
theorem truncDeg_spec (M : ℕ) : 2 * (truncDeg M * (truncDeg M + 2)) ≤ M :=
  Nat.findGreatest_spec (P := fun L => 2 * (L * (L + 2)) ≤ M) (Nat.zero_le M) (by simp)

/-- The maximality of `L_M`, first inequality of `eq:FFTruncationDegree`:
`M < 2 (L_M + 1)(L_M + 3)`. -/
theorem lt_truncDeg_succ (M : ℕ) : M < 2 * ((truncDeg M + 1) * (truncDeg M + 3)) := by
  by_cases h : truncDeg M + 1 ≤ M
  · have h' : ¬ 2 * ((truncDeg M + 1) * (truncDeg M + 1 + 2)) ≤ M :=
      Nat.findGreatest_is_greatest (P := fun L => 2 * (L * (L + 2)) ≤ M) (n := M)
        (k := truncDeg M + 1) (Nat.lt_succ_self _) h
    rw [show truncDeg M + 1 + 2 = truncDeg M + 3 by ring] at h'
    exact not_le.mp h'
  · push Not at h
    nlinarith

/-- `eq:FFErrorDecay`: `C 2^{-(L_M+1)} ≤ 2 C 2^{-√(M/2)}`, written as
`C (1/2)^(L_M+1) ≤ 2 C (1/2)^((1/√2) √M)`. -/
theorem geom_le_sqrt {C : ℝ} (hC : 0 ≤ C) (M : ℕ) :
    C * (1 / 2) ^ (truncDeg M + 1) ≤ 2 * C * (1 / 2 : ℝ) ^ (1 / √2 * √(M : ℝ)) := by
  set L := truncDeg M
  -- `eq:FFTruncationDegree`: `M < 2 (L+1)(L+3) ≤ 2 (L+2)²`.
  have hML : (M : ℝ) < 2 * ((L : ℝ) + 2) ^ 2 := by
    have h : (M : ℝ) < 2 * (((L : ℝ) + 1) * ((L : ℝ) + 3)) := by
      exact_mod_cast lt_truncDeg_succ M
    nlinarith
  -- Taking the square root: `√(M/2) = (1/√2) √M < L + 2`.
  have hs : 1 / √2 * √(M : ℝ) ≤ (L : ℝ) + 2 := by
    have h2 : (0 : ℝ) < √2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2,
      show ((L : ℝ) + 2) * √2 = √(2 * ((L : ℝ) + 2) ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hML.le
  have hpow : (1 / 2 : ℝ) ^ (L + 2) ≤ (1 / 2 : ℝ) ^ (1 / √2 * √(M : ℝ)) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    push_cast
    exact hs
  calc C * (1 / 2) ^ (L + 1) = 2 * C * (1 / 2) ^ (L + 2) := by ring
    _ ≤ 2 * C * (1 / 2 : ℝ) ^ (1 / √2 * √(M : ℝ)) := by gcongr

/-- Steps "Choice of the Approximation" to "Rate" of the proof of `thm:EffectiveExponentFF`
(`eq:FFEffectiveRate`): `γ_eff(FF(B_J), D_VSH) = ∞`, from the geometric bound
`eq:FFSVGeometric` with `q = 1/2`. -/
theorem effExp_eq_top (T : E →L[ℂ] F) (σTE σTM : ℕ → ℝ) (vTE vTM : ℕ → ℤ → E)
    (Φ Ψ : ℕ → ℤ → F)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < σTE ℓ ∧ 0 < σTM ℓ)
    (hu : Orthonormal ℂ (Mode.sel Φ Ψ))
    (hRep : ∀ J : E,
      Summable (fun μ : Mode => ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2) ∧
      ∑' μ : Mode, ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2 ≤ ‖J‖ ^ 2 ∧
      HasSum (fun μ : Mode =>
        ((sv σTE σTM μ : ℂ) * inner ℂ (Mode.sel vTE vTM μ) J) • Mode.sel Φ Ψ μ) (T J))
    (hGeom : ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ ≤ C * (1 / 2) ^ ℓ ∧ σTM ℓ ≤ C * (1 / 2) ^ ℓ)
    (e : ℕ ≃ Mode) (φ : ℕ → F) (hφ : IsVSHDictionary Φ Ψ e φ) :
    effExp ℂ (T '' Metric.closedBall 0 1) φ = ⊤ := by
  obtain ⟨C, hC, hCb⟩ := hGeom
  -- The largest singular value `σ_max` exists (`eq:FFPolynomial`): the sequence
  -- `s_ℓ = max {σ^TE_ℓ, σ^TM_ℓ}` is nonnegative and tends to zero.
  set s : ℕ → ℝ := fun ℓ => if 1 ≤ ℓ then max (σTE ℓ) (σTM ℓ) else 0 with hs
  have hs0 : ∀ ℓ, 0 ≤ s ℓ := fun ℓ => by
    simp only [hs]
    split_ifs with h
    · exact le_max_of_le_left (hσ ℓ h).1.le
    · exact le_rfl
  have hsC : ∀ ℓ, s ℓ ≤ C * (1 / 2) ^ ℓ := fun ℓ => by
    simp only [hs]
    split_ifs with h
    · exact max_le (hCb ℓ h).1 (hCb ℓ h).2
    · positivity
  have hlim : Tendsto s atTop (𝓝 0) := by
    have h0 : Tendsto (fun ℓ : ℕ => C * (1 / 2 : ℝ) ^ ℓ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hs0 hsC
  obtain ⟨ℓ₀, -, hmax⟩ := exists_isGreatest_tail s hs0 hlim 0
  set σmax := s ℓ₀
  have hσmax : ∀ μ : Mode, sv σTE σTM μ ≤ σmax := fun μ => by
    have h1 : sv σTE σTM μ ≤ s μ.ℓ := by
      obtain ⟨t, ℓ, m, h1, -, -⟩ := μ
      simp only [hs, h1, ↓reduceIte]
      cases t
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact h1.trans (hmax.2 ⟨μ.ℓ, μ.one_le, rfl⟩)
  -- For every `γ ≥ 0`, the error is in `O(M^{-γ})` for the polynomial `π(M) = M + ⌈σ_max⌉`.
  have hrate : ∀ γ : ℝ, 0 ≤ γ →
      EffRate ℂ (T '' Metric.closedBall 0 1) φ (truncPoly σmax) γ := by
    intro γ _
    -- `eq:FFDecayAgainstPower`, by `lem:ExpBeatsPower` with `q = 1/2` and `c = 1/√2`.
    have hlimγ := expBeatsPower_nat (q := 1 / 2) (c := 1 / √2) (by norm_num) (by norm_num)
      (by positivity) γ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlimγ.eventually (gt_mem_nhds one_pos))
    refine ⟨2 * C, by positivity, (N : ℝ) + 1, by positivity, fun M hM => ?_⟩
    have hMN : N ≤ M := by
      have : (N : ℝ) ≤ M := by linarith
      exact_mod_cast this
    have hMpos : (0 : ℝ) < M := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    -- `eq:FFTruncationError`: the singular values of degree `ℓ > L_M` are at most
    -- `C (1/2)^(L_M+1)`.
    have hτ : ∀ μ : Mode, truncDeg M < μ.ℓ →
        sv σTE σTM μ ≤ C * (1 / 2) ^ (truncDeg M + 1) := fun μ hμ => by
      have h1 : sv σTE σTM μ ≤ C * (1 / 2) ^ μ.ℓ := by
        obtain ⟨t, ℓ, m, h1, -, -⟩ := μ
        cases t
        · exact (hCb ℓ h1).1
        · exact (hCb ℓ h1).2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hμ) hC.le)
    refine (effError_le T σTE σTM vTE vTM Φ Ψ hσ hu hRep e φ hφ hσmax (by positivity) hτ
      (truncDeg_spec M)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hq : (1 / 2 : ℝ) ^ (1 / √2 * √(M : ℝ)) ≤ (M : ℝ) ^ (-γ) := by
      have hpos : 0 < (M : ℝ) ^ γ := Real.rpow_pos_of_pos hMpos γ
      rw [Real.rpow_neg hMpos.le, ← one_div, le_div_iff₀ hpos, mul_comm]
      exact (hN M hMN).le
    calc C * (1 / 2) ^ (truncDeg M + 1)
        ≤ 2 * C * (1 / 2 : ℝ) ^ (1 / √2 * √(M : ℝ)) := geom_le_sqrt hC.le M
      _ ≤ 2 * C * (M : ℝ) ^ (-γ) := by gcongr
  -- The supremum in `eq:FFRateRecalled` is infinite.
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ effExp ℂ (T '' Metric.closedBall 0 1) φ :=
        le_sSup ⟨r, ⟨r.2, truncPoly σmax, hrate r r.2⟩, rfl⟩

end EffExpFF

open EffExpFF NFTruncationBoundary

section Main

attribute [local instance] InnerProductSpace.complexToReal

/-- **Theorem (Effective Rate of the Far Fields and Optimality of the VSH)**,
`thm:EffectiveExponentFF` (`eq:EffectiveExponentFF`):
`γ_eff(FF(B_J), D_VSH) = ∞ = γ*(FF(B_J))`, and `FF(B_J)` is optimally representable by the VSH
dictionary (`def:optimal_dictionary`).

Here `E` is the space of current densities, `F` the far-field space, `T` the far-field
operator, `FF(B_J) = T(B_J)` with the unit ball `B_J = closedBall 0 1`, `Φ`, `Ψ` the normalized
vector spherical harmonics, `vTE`, `vTM` the right singular vectors and `σTE`, `σTM` the singular
values; the hypotheses are listed in the file header. -/
theorem effectiveExponentFF {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (j : ℕ → ℝ → ℝ) (J : ℝ → ℝ → ℝ)
    -- Olver et al. (10.47.3)
    (hjJ : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = √(Real.pi / (2 * x)) * J ((ℓ : ℝ) + 1 / 2) x)
    -- Olver et al. (10.14.4)
    (hJ : ∀ ν x : ℝ, 0 ≤ ν → 0 < x → |J ν x| ≤ (x / 2) ^ ν / Real.Gamma (ν + 1))
    -- Olver et al. (10.51.2), `eq:BesselRecurrence`
    (hD : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (j ℓ) (j (ℓ - 1) x - ((ℓ : ℝ) + 1) / x * j ℓ x) x)
    {a k Z : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z)
    (T : E →L[ℂ] F) (normM normN σTE σTM : ℕ → ℝ) (vTE vTM : ℕ → ℤ → E) (Φ Ψ : ℕ → ℤ → F)
    -- `lem:MultipoleNorms`, `eq:norm_M_reg` and `eq:norm_N_reg`
    (hM : ∀ ℓ : ℕ, 1 ≤ ℓ → normM ℓ ^ 2 = ∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
    (hN : ∀ ℓ : ℕ, 1 ≤ ℓ → normN ℓ ^ 2 = 1 / k ^ 2 * ∫ r in (0 : ℝ)..a,
      (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + ℓ * (ℓ + 1) * j ℓ (k * r) ^ 2))
    -- `thm:FFSingularValues`, `eq:FF_sv_TE`, `eq:FF_sv_TM`, and the positivity
    (hσTE : ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ = k * √Z * normM ℓ)
    (hσTM : ∀ ℓ : ℕ, 1 ≤ ℓ → σTM ℓ = k * √Z * normN ℓ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → 0 < σTE ℓ ∧ 0 < σTM ℓ)
    -- Colton and Kress (`lem:vsh_orthonormal`): the `Φ_{ℓm}`, `Ψ_{ℓm}` are orthonormal
    (hu : Orthonormal ℂ (Mode.sel Φ Ψ))
    -- `thm:FarFieldRepresentation`, `eq:FarFieldRepresentation` and `eq:Bessel_coefficients`
    (hRep : ∀ J : E,
      Summable (fun μ : Mode => ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2) ∧
      ∑' μ : Mode, ‖inner ℂ (Mode.sel vTE vTM μ) J‖ ^ 2 ≤ ‖J‖ ^ 2 ∧
      HasSum (fun μ : Mode =>
        ((sv σTE σTM μ : ℂ) * inner ℂ (Mode.sel vTE vTM μ) J) • Mode.sel Φ Ψ μ) (T J))
    -- `cor:EllipsoidEntropy` (hypothesis of `thm:OptimalExponentFF`)
    (hEntropy : ∀ (e : ℕ → F) (σ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes σ →
      IsCompact (ellipsoid e σ) ∧ ∀ ε : ℝ, 0 < ε → ε < σ 0 →
        ∃ N : ℕ, coveringNumber ε (ellipsoid e σ) = N ∧
          Real.logb 2 N ≤ (countingFn σ (ε / 4) : ℝ) *
            Real.logb 2 (4 * √(countingFn σ (ε / 4) : ℝ) * σ 0 / ε + 1))
    -- `lem:FarFieldRealEllipsoid` (hypothesis of `thm:OptimalExponentFF`)
    (hEll : ∃ (e : ℕ → F) (τ : ℕ → ℝ) (deg : ℕ → ℕ), Orthonormal ℝ e ∧ IsSemiAxes τ ∧
      T '' Metric.closedBall 0 1 = ellipsoid e τ ∧
      (∀ i, 1 ≤ deg i ∧ (τ i = σTE (deg i) ∨ τ i = σTM (deg i))) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → Set.ncard {i | deg i = ℓ} = 4 * (2 * ℓ + 1))
    (e : ℕ ≃ Mode) (φ : ℕ → F) (hφ : IsVSHDictionary Φ Ψ e φ) :
    effExp ℂ (T '' Metric.closedBall 0 1) φ = ⊤ ∧ optExp (T '' Metric.closedBall 0 1) = ⊤ ∧
      OptimallyRepresentable ℂ (T '' Metric.closedBall 0 1) φ := by
  -- `eq:xf_derivative` from Olver et al. (10.51.2), by `lem:BesselRecurrence`.
  have hrec : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x := by
    intro ℓ hℓ x hx
    have h1 : HasDerivAt (fun t : ℝ => ((j ℓ t : ℝ) : ℂ))
        (((j (ℓ - 1) x : ℝ) : ℂ) - ((ℓ : ℂ) + 1) / (x : ℂ) * ((j ℓ x : ℝ) : ℂ)) x := by
      have := (hD ℓ hℓ x hx).ofReal_comp
      convert this using 1
      push_cast
      ring
    have h2 := besselRecurrence (fun n t => ((j n t : ℝ) : ℂ)) ℓ hℓ x hx h1
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2
    simpa [Function.comp_def] using h3
  -- `cor:FFSingularValuesGeometric` with `q = 1/2`.
  have hGeom := (ffSingularValuesGeometric j J hjJ hJ hrec ha hk hZ (q := 1 / 2) (by norm_num)
    (by norm_num) normM normN σTE σTM hM hN hσTE hσTM).1
  -- Steps "Choice of the Approximation" to "Rate": `eq:FFEffectiveRate`.
  have heff := effExp_eq_top T σTE σTM vTE vTM Φ Ψ hσ hu hRep hGeom e φ hφ
  -- Step "Optimality": `thm:OptimalExponentFF`.
  obtain ⟨hcompact, -, hopt⟩ := optimalExponentFF (H := F) (T '' Metric.closedBall 0 1) σTE σTM
    hEntropy hGeom hEll
  have hne : (T '' Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨T 0, Set.mem_image_of_mem T (Metric.mem_closedBall_self zero_le_one)⟩
  exact ⟨heff, hopt, hne, hcompact, heff.trans hopt.symm⟩

end Main

end Thesis

/-! ## Theorem `thm:effexp_le_optexp` -/

namespace Thesis

namespace EffExpLeOpt

open NFTruncationBoundary

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- If `|t| ≤ N`, then the nearest integer `round t` satisfies `|round t| ≤ N`. -/
theorem abs_round_le {t : ℝ} {N : ℕ} (h : |t| ≤ N) : |round t| ≤ (N : ℤ) := by
  have h1 := abs_sub_round t
  rw [abs_le] at h h1
  rw [abs_le]
  constructor
  · have h2 : ((-(N : ℤ) - 1 : ℤ) : ℝ) < ((round t : ℤ) : ℝ) := by push_cast; linarith
    have h3 := Int.cast_lt.mp h2
    omega
  · have h2 : ((round t : ℤ) : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 := Int.cast_lt.mp h2
    omega

/-- The grid `{(n₁ + n₂ i) δ : |n₁|, |n₂| ≤ N}` of scalars (for `𝕜 = ℝ` the factor `i` is `0`). -/
noncomputable def grid (N : ℕ) (δ : ℝ) : Finset 𝕜 :=
  ((Icc (-(N : ℤ)) N) ×ˢ (Icc (-(N : ℤ)) N)).image
    fun p => (((p.1 : ℝ) * δ : ℝ) : 𝕜) + (((p.2 : ℝ) * δ : ℝ) : 𝕜) * RCLike.I

theorem card_grid_le (N : ℕ) (δ : ℝ) : (grid (𝕜 := 𝕜) N δ).card ≤ (2 * N + 1) ^ 2 := by
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc]
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this, sq]

/-- Every scalar of absolute value at most `R ≤ N δ` has distance at most `δ` from the grid. -/
theorem exists_grid {N : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hRN : R / δ ≤ N) (z : 𝕜) (hz : ‖z‖ ≤ R) :
    ∃ q ∈ grid (𝕜 := 𝕜) N δ, ‖z - q‖ ≤ δ := by
  set n₁ := round (RCLike.re z / δ)
  set n₂ := round (RCLike.im z / δ)
  have hb : ∀ t : ℝ, |t| ≤ R → |t / δ| ≤ N := fun t ht => by
    rw [abs_div, abs_of_pos hδ]
    exact (div_le_div_of_nonneg_right ht hδ.le).trans hRN
  have h₁ := abs_round_le (hb _ ((RCLike.abs_re_le_norm z).trans hz))
  have h₂ := abs_round_le (hb _ ((RCLike.abs_im_le_norm z).trans hz))
  refine ⟨_, mem_image.mpr ⟨(n₁, n₂), mem_product.mpr
    ⟨mem_Icc.mpr (abs_le.mp h₁), mem_Icc.mpr (abs_le.mp h₂)⟩, rfl⟩, ?_⟩
  have herr : ∀ t : ℝ, |t - round (t / δ) * δ| ≤ δ / 2 := fun t => by
    have h := abs_sub_round (t / δ)
    have he : t - round (t / δ) * δ = δ * (t / δ - round (t / δ)) := by
      field_simp
    rw [he, abs_mul, abs_of_pos hδ]
    nlinarith
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_I]
    split_ifs <;> norm_num
  have hz' : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
  calc ‖z - ((((n₁ : ℝ) * δ : ℝ) : 𝕜) + (((n₂ : ℝ) * δ : ℝ) : 𝕜) * RCLike.I)‖
      = ‖((RCLike.re z - n₁ * δ : ℝ) : 𝕜) + ((RCLike.im z - n₂ * δ : ℝ) : 𝕜) * RCLike.I‖ := by
        conv_lhs => rw [hz']
        congr 1
        push_cast
        ring
    _ ≤ |RCLike.re z - n₁ * δ| + |RCLike.im z - n₂ * δ| * 1 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        gcongr
    _ ≤ δ / 2 + δ / 2 * 1 := by gcongr <;> exact herr _
    _ = δ := by ring

/-- A finite net of a ball in a subspace of dimension at most `M`: every element `g` of `V` with
`‖g‖ ≤ R` has distance at most `M δ` from a set of at most `((2 ⌈R/δ⌉ + 1)²)^M` elements.
(The coordinates in an orthonormal basis of `V` are rounded to the grid.) -/
theorem exists_net_subspace (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V] {M : ℕ}
    (hV : Module.finrank 𝕜 V ≤ M) {R δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset H, S.card ≤ ((2 * ⌈R / δ⌉₊ + 1) ^ 2) ^ M ∧
      ∀ g ∈ V, ‖g‖ ≤ R → ∃ s ∈ S, ‖g - s‖ ≤ M * δ := by
  classical
  set N := ⌈R / δ⌉₊
  set d := Module.finrank 𝕜 V
  let b := stdOrthonormalBasis 𝕜 V
  set Q := grid (𝕜 := 𝕜) N δ
  refine ⟨(Fintype.piFinset fun _ : Fin d => Q).image fun q => ∑ k, q k • (b k : H), ?_, ?_⟩
  · calc _ ≤ (Fintype.piFinset fun _ : Fin d => Q).card := card_image_le
      _ = Q.card ^ d := by simp
      _ ≤ ((2 * N + 1) ^ 2) ^ d := Nat.pow_le_pow_left (card_grid_le N δ) d
      _ ≤ ((2 * N + 1) ^ 2) ^ M := Nat.pow_le_pow_right (by positivity) hV
  · intro g hg hgR
    let g' : V := ⟨g, hg⟩
    have hbk : ∀ k, ‖(b k : H)‖ = 1 := fun k => b.orthonormal.1 k
    have hz : ∀ k, ‖b.repr g' k‖ ≤ R := fun k => by
      rw [b.repr_apply_apply]
      calc ‖inner 𝕜 (b k) g'‖ ≤ ‖b k‖ * ‖g'‖ := norm_inner_le_norm _ _
        _ = ‖g‖ := by rw [b.orthonormal.1 k, one_mul]; rfl
        _ ≤ R := hgR
    choose q hq hqz using fun k => exists_grid hδ (Nat.le_ceil _) (b.repr g' k) (hz k)
    refine ⟨∑ k, q k • (b k : H), mem_image.mpr ⟨q, Fintype.mem_piFinset.mpr hq, rfl⟩, ?_⟩
    have hgsum : g = ∑ k, b.repr g' k • (b k : H) := by
      have := congrArg Subtype.val (b.sum_repr g')
      simpa [g'] using this.symm
    rw [hgsum, ← sum_sub_distrib]
    calc ‖∑ k, (b.repr g' k • (b k : H) - q k • (b k : H))‖
        ≤ ∑ k, ‖b.repr g' k • (b k : H) - q k • (b k : H)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, δ := sum_le_sum fun k _ => by
          rw [← sub_smul, norm_smul, hbk, mul_one]
          exact hqz k
      _ = d * δ := by simp
      _ ≤ M * δ := by gcongr

/-- A finite net of `C` from the effective error: if `ε^π_{C,D}(M) < η` and `‖f‖ ≤ R` on `C`,
then at most `⌊π(M)⌋^M ((2 ⌈(R+η)/δ⌉ + 1)²)^M` elements approximate every element of `C` with
error at most `η + M δ`.  (One net for each of the `binom(⌊π(M)⌋, M)` index sets.) -/
theorem exists_net_of_effError {C : Set H} {φ : ℕ → H} {π : Polynomial ℝ} {M : ℕ}
    {R η δ : ℝ} (hR : ∀ f ∈ C, ‖f‖ ≤ R) (hη : effError 𝕜 C φ π M < ENNReal.ofReal η)
    (hδ : 0 < δ) :
    ∃ S : Finset H, S.card ≤ ⌊π.eval (M : ℝ)⌋₊ ^ M * ((2 * ⌈(R + η) / δ⌉₊ + 1) ^ 2) ^ M ∧
      ∀ f ∈ C, ∃ s ∈ S, ‖f - s‖ ≤ η + M * δ := by
  classical
  set P := ⌊π.eval (M : ℝ)⌋₊
  set A := (2 * ⌈(R + η) / δ⌉₊ + 1) ^ 2
  have hnet : ∀ I : Finset ℕ, ∃ S : Finset H, S.card ≤ A ^ I.card ∧
      ∀ g ∈ Submodule.span 𝕜 ((I.image φ : Finset H) : Set H), ‖g‖ ≤ R + η →
        ∃ s ∈ S, ‖g - s‖ ≤ I.card * δ := fun I =>
    exists_net_subspace _ ((finrank_span_finset_le_card _).trans card_image_le) hδ
  choose Snet hScard hSnet using hnet
  refine ⟨(powersetCard M (range P)).biUnion Snet, ?_, ?_⟩
  · calc _ ≤ ∑ I ∈ powersetCard M (range P), (Snet I).card := card_biUnion_le
      _ ≤ ∑ _I ∈ powersetCard M (range P), A ^ M := sum_le_sum fun I hI => by
          have h := (mem_powersetCard.mp hI).2
          rw [← h]
          exact hScard I
      _ = P.choose M * A ^ M := by rw [sum_const, card_powersetCard, card_range, smul_eq_mul]
      _ ≤ P ^ M * A ^ M := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
  · intro f hf
    have h1 : (⨅ (I : Finset ℕ) (c : ℕ → 𝕜) (_ : Admissible 𝕜 π M I c),
        ‖f - ∑ i ∈ I, c i • φ i‖ₑ) < ENNReal.ofReal η :=
      lt_of_le_of_lt (le_iSup₂ (f := fun f (_ : f ∈ C) =>
        ⨅ (I : Finset ℕ) (c : ℕ → 𝕜) (_ : Admissible 𝕜 π M I c),
          ‖f - ∑ i ∈ I, c i • φ i‖ₑ) f hf) hη
    obtain ⟨I, h2⟩ := iInf_lt_iff.mp h1
    obtain ⟨c, h3⟩ := iInf_lt_iff.mp h2
    obtain ⟨hadm, h4⟩ := iInf_lt_iff.mp h3
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff'] at h4
    obtain ⟨hfg, -⟩ := h4
    obtain ⟨hcard, hidx, -⟩ := hadm
    set g := ∑ i ∈ I, c i • φ i
    have hIP : I ∈ powersetCard M (range P) := by
      refine mem_powersetCard.mpr ⟨fun i hi => mem_range.mpr ?_, hcard⟩
      have : ((i + 1 : ℕ) : ℝ) ≤ π.eval (M : ℝ) := by push_cast; exact hidx i hi
      exact Nat.lt_of_succ_le (Nat.le_floor this)
    have hgV : g ∈ Submodule.span 𝕜 ((I.image φ : Finset H) : Set H) :=
      Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (mem_image_of_mem φ hi)))
    have hgR : ‖g‖ ≤ R + η := by
      calc ‖g‖ = ‖f - (f - g)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f‖ + ‖f - g‖ := norm_sub_le _ _
        _ ≤ R + η := by linarith [hR f hf]
    obtain ⟨s, hs, hgs⟩ := hSnet I g hgV hgR
    refine ⟨s, mem_biUnion.mpr ⟨I, hIP, hs⟩, ?_⟩
    rw [hcard] at hgs
    calc ‖f - s‖ ≤ ‖f - g‖ + ‖g - s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + M * δ := by linarith

/-- From a finite net with at most `2^a` elements and error `ρ` to the code length: by
`lem:CodeLengthUpper` (via an internal covering with error `2ρ`),
`L(2ρ, C) ≤ max {1, a}`. -/
theorem codeLength_le_of_net {C : Set H} (hne : C.Nonempty) {S : Finset H} {ρ : ℝ}
    (hS : ∀ f ∈ C, ∃ s ∈ S, ‖f - s‖ ≤ ρ) {a : ℕ} (ha : S.card ≤ 2 ^ a) :
    ∃ n : ℕ, codeLength (2 * ρ) C = n ∧ n ≤ max 1 a := by
  classical
  let pick : H → H := fun s => if h : ∃ f ∈ C, ‖f - s‖ ≤ ρ then h.choose else hne.some
  have hpick : ∀ s, pick s ∈ C := fun s => by
    simp only [pick]
    split_ifs with h
    exacts [h.choose_spec.1, hne.some_mem]
  have hcov : IsCovering (2 * ρ) C (S.image pick) := by
    refine ⟨fun x hx => ?_, fun f hf => ?_⟩
    · obtain ⟨s, -, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hx)
      exact hpick s
    · obtain ⟨s, hs, hfs⟩ := hS f hf
      have h : ∃ f ∈ C, ‖f - s‖ ≤ ρ := ⟨f, hf, hfs⟩
      refine ⟨pick s, mem_image_of_mem _ hs, ?_⟩
      have hps : ‖pick s - s‖ ≤ ρ := by
        simp only [pick]
        split_ifs
        exact h.choose_spec.2
      calc ‖f - pick s‖ ≤ ‖f - s‖ + ‖s - pick s‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖f - s‖ + ‖pick s - s‖ := by rw [norm_sub_rev s]
        _ ≤ 2 * ρ := by linarith
  have hK := coveringNumber_le hcov
  obtain ⟨K, hK'⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hK)
  have hKle : K ≤ (S.image pick).card := by rw [← hK'] at hK; exact_mod_cast hK
  have hup := codeLengthUpper hne hK'.symm
  have hclog : Nat.clog 2 K ≤ a := Nat.clog_le_of_le_pow (hKle.trans (card_image_le.trans ha))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hup)
  refine ⟨n, hn.symm, ?_⟩
  rw [← hn] at hup
  have : n ≤ max 1 (Nat.clog 2 K) := by exact_mod_cast hup
  exact this.trans (max_le_max le_rfl hclog)

/-- `Nat.log 2 n ≤ y^t / (t ln 2)` for `n ≤ y` and `t > 0`, from `ln x ≤ x^t / t`. -/
theorem natLog_le_rpow {n : ℕ} {y t : ℝ} (hny : (n : ℝ) ≤ y) (ht : 0 < t) :
    (Nat.log 2 n : ℝ) ≤ y ^ t / (t * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hy : 0 ≤ y := by simpa using hny
    simp only [Nat.log_zero_right, CharP.cast_eq_zero]
    exact div_nonneg (Real.rpow_nonneg hy t) (by positivity)
  have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have h' := Real.log_le_log (by positivity) h
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h'
  have h2 : Real.log n ≤ (n : ℝ) ^ t / t := Real.log_le_rpow_div (by positivity) ht
  have h3 : (n : ℝ) ^ t ≤ y ^ t := Real.rpow_le_rpow (by positivity) hny ht.le
  rw [le_div_iff₀ (by positivity)]
  calc (Nat.log 2 n : ℝ) * (t * Real.log 2) = t * ((Nat.log 2 n) * Real.log 2) := by ring
    _ ≤ t * ((n : ℝ) ^ t / t) := by gcongr; linarith
    _ = (n : ℝ) ^ t := by field_simp
    _ ≤ y ^ t := h3

/-- Growth of a polynomial: `π(x) ≤ (∑ |aᵢ|) x^D` for `x ≥ 1`, `D` the degree. -/
theorem poly_le (π : Polynomial ℝ) {x : ℝ} (hx : 1 ≤ x) :
    π.eval x ≤ (∑ i ∈ range (π.natDegree + 1), |π.coeff i|) * x ^ π.natDegree := by
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ π.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  calc π.coeff i * x ^ i ≤ |π.coeff i| * x ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
    _ ≤ |π.coeff i| * x ^ π.natDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (abs_nonneg _)

/-- From the effective rate to the code length: if `ε^π_{C,D}(M) ∈ O(M^{-γ})` and
`0 < γ' < γ`, then `L(ε, C) ∈ O(ε^{-1/γ'})`.  The code of `f ∈ C` consists of the index set of
an admissible linear combination of `M ~ ε^{-1/γ}` terms with error `< ε/4`
(`M log π(M)` bits) and the rounded coordinates of this combination in an orthonormal basis of
the span of its terms (`O(M log(M/ε))` bits). -/
theorem hasRate_of_effRate {C : Set H} (hne : C.Nonempty) {R : ℝ} (hR : ∀ f ∈ C, ‖f‖ ≤ R)
    {φ : ℕ → H} {π : Polynomial ℝ} {γ γ' : ℝ} (hγ' : 0 < γ') (hγγ' : γ' < γ)
    (hrate : EffRate 𝕜 C φ π γ) : HasRate C γ' := by
  obtain ⟨K, hK, M₀, -, hbound⟩ := hrate
  have hγ : 0 < γ := hγ'.trans hγγ'
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hne.some_mem)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Constants.
  set D := π.natDegree with hD
  set B := ∑ i ∈ range (D + 1), |π.coeff i| with hBdef
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  set c₀ : ℕ := ⌈M₀⌉₊ with hc₀
  set A1 : ℝ := (8 * K) ^ (1 / γ) + c₀ + 2 with hA1def
  have hA1 : 0 < A1 := by rw [hA1def]; positivity
  set A2 : ℝ := B * A1 ^ D + 2 * (4 * A1 * (R + 1) + 1) + 1 with hA2def
  have hA2 : 0 < A2 := by rw [hA2def]; positivity
  set e : ℝ := (D : ℝ) / γ + 1 + 1 / γ with hedef
  have he : 0 < e := by rw [hedef]; positivity
  set s : ℝ := 1 / γ' - 1 / γ with hsdef
  have hs : 0 < s := by
    have : 1 / γ < 1 / γ' := one_div_lt_one_div_of_lt hγ' hγγ'
    rw [hsdef]; linarith
  set t : ℝ := s / e with htdef
  have ht : 0 < t := div_pos hs he
  have het : e * t = s := by rw [htdef]; field_simp
  set c₁ : ℝ := A2 ^ t / (t * Real.log 2) with hc₁def
  have hc₁ : 0 ≤ c₁ := by rw [hc₁def]; positivity
  set A3 : ℝ := 3 * (c₁ + 1) with hA3def
  have hA3 : 0 < A3 := by rw [hA3def]; positivity
  refine ⟨1 + A1 * A3, by positivity, 1, one_pos, fun ε hε hε1 => ?_⟩
  set x : ℝ := 1 / ε with hxdef
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hx1 : 1 ≤ x := by rw [hxdef, le_div_iff₀ hε]; linarith
  have hεx : ε * x = 1 := by rw [hxdef]; field_simp
  have hxpow : ∀ p : ℝ, 0 ≤ p → 1 ≤ x ^ p := fun p hp => Real.one_le_rpow hx1 hp
  -- Choice of the number of terms `M ≥ (8K/ε)^{1/γ}` with `M > M₀`.
  set y : ℝ := (8 * K * x) ^ (1 / γ) with hydef
  have hy0 : 0 < y := by rw [hydef]; positivity
  set M : ℕ := ⌈y⌉₊ + (c₀ + 1) with hMdef
  have hMcast : (M : ℝ) = ⌈y⌉₊ + c₀ + 1 := by rw [hMdef]; push_cast; ring
  have hyM : y ≤ M := by
    rw [hMcast]
    linarith [Nat.le_ceil y, (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀)]
  have hMpos : (0 : ℝ) < M := hy0.trans_le hyM
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hMcast]
    linarith [(Nat.cast_nonneg ⌈y⌉₊ : (0 : ℝ) ≤ _), (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀)]
  have hMM₀ : M₀ < M := by
    rw [hMcast]
    linarith [Nat.le_ceil M₀, (Nat.cast_nonneg ⌈y⌉₊ : (0 : ℝ) ≤ _)]
  have hMx : (M : ℝ) ≤ A1 * x ^ (1 / γ) := by
    have h1 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
    have h2 : y = (8 * K) ^ (1 / γ) * x ^ (1 / γ) := Real.mul_rpow (by positivity) hx0.le
    have h3 := hxpow (1 / γ) (by positivity)
    have h4 : ((c₀ : ℝ) + 2) * 1 ≤ ((c₀ : ℝ) + 2) * x ^ (1 / γ) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [hMcast, hA1def]
    linarith
  -- `K M^{-γ} < ε/4`, so the error of the best admissible linear combinations is `< ε/4`.
  have hMγ : 8 * K * x ≤ (M : ℝ) ^ γ := by
    have h1 : y ^ γ = 8 * K * x := by
      rw [hydef, ← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow hy0.le hyM hγ.le
  have hKM : K * (M : ℝ) ^ (-γ) < ε / 4 := by
    have hMγpos : 0 < (M : ℝ) ^ γ := Real.rpow_pos_of_pos hMpos γ
    rw [Real.rpow_neg hMpos.le, ← div_eq_mul_inv, div_lt_iff₀ hMγpos]
    have h8 : ε / 4 * (8 * K * x) = 2 * K := by
      rw [show ε / 4 * (8 * K * x) = 2 * K * (ε * x) by ring, hεx, mul_one]
    linarith [mul_le_mul_of_nonneg_left hMγ (by positivity : (0 : ℝ) ≤ ε / 4)]
  have hη : effError 𝕜 C φ π M < ENNReal.ofReal (ε / 4) :=
    (hbound M hMM₀).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hKM)
  -- The net, with `δ = ε/(4M)`, so that `η + M δ = ε/2`.
  set δ : ℝ := ε / (4 * M) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hMδ : (M : ℝ) * δ = ε / 4 := by rw [hδdef]; field_simp
  obtain ⟨S, hScard, hS⟩ := exists_net_of_effError hR hη hδ
  set P := ⌊π.eval (M : ℝ)⌋₊ with hPdef
  set N := ⌈(R + ε / 4) / δ⌉₊ with hNdef
  set Y := P + (2 * N + 1) with hYdef
  set u := Nat.log 2 Y + 1 with hudef
  have hYu : Y < 2 ^ u := Nat.lt_pow_succ_log_self one_lt_two Y
  have hcard : S.card ≤ 2 ^ (M * (3 * u)) := by
    have hP : P ≤ 2 ^ u := (Nat.le_add_right P _).trans hYu.le
    have hN : 2 * N + 1 ≤ 2 ^ u := (Nat.le_add_left _ P).trans hYu.le
    calc S.card ≤ P ^ M * ((2 * N + 1) ^ 2) ^ M := hScard
      _ ≤ (2 ^ u) ^ M * ((2 ^ u) ^ 2) ^ M := by gcongr
      _ = 2 ^ (M * (3 * u)) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          ring
  -- The code length: `L(ε, C) ≤ max {1, 3 M u}`.
  obtain ⟨n, hn, hnle⟩ := codeLength_le_of_net hne (ρ := ε / 2)
    (fun f hf => by
      obtain ⟨s, hs, hfs⟩ := hS f hf
      exact ⟨s, hs, by linarith⟩) hcard
  rw [show 2 * (ε / 2) = ε by ring] at hn
  refine ⟨n, hn, ?_⟩
  -- Growth: `P ≤ B A1^D x^e` and `N ≤ (4 A1 (R+1) + 1) x^e`, so `Y ≤ A2 x^e`.
  have hPx : (P : ℝ) ≤ B * A1 ^ D * x ^ e := by
    have h1 : (P : ℝ) ≤ B * (M : ℝ) ^ D := by
      by_cases h : 0 ≤ π.eval (M : ℝ)
      · exact (Nat.floor_le h).trans (poly_le π hM1)
      · have : P = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [this, Nat.cast_zero]
        positivity
    have h2 : (M : ℝ) ^ D ≤ A1 ^ D * x ^ e := by
      calc (M : ℝ) ^ D ≤ (A1 * x ^ (1 / γ)) ^ D := pow_le_pow_left₀ hMpos.le hMx D
        _ = A1 ^ D * x ^ (1 / γ * D) := by
            rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / γ)), ← Real.rpow_mul hx0.le]
        _ ≤ A1 ^ D * x ^ e := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
              (by positivity)
            rw [hedef]
            have : 1 / γ * (D : ℝ) = D / γ := by ring
            rw [this]
            have : 0 ≤ 1 / γ := by positivity
            linarith
    calc (P : ℝ) ≤ B * (M : ℝ) ^ D := h1
      _ ≤ B * (A1 ^ D * x ^ e) := mul_le_mul_of_nonneg_left h2 hB
      _ = B * A1 ^ D * x ^ e := by ring
  have hNx : (N : ℝ) ≤ (4 * A1 * (R + 1) + 1) * x ^ e := by
    have h1 : (N : ℝ) < (R + ε / 4) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (R + ε / 4) / δ = 4 * ((M : ℝ) * x) * (R + ε / 4) := by
      rw [hδdef, hxdef]
      field_simp
    have h3 : R + ε / 4 ≤ R + 1 := by linarith
    have h4 : (M : ℝ) * x ≤ A1 * x ^ e := by
      calc (M : ℝ) * x ≤ A1 * x ^ (1 / γ) * x := mul_le_mul_of_nonneg_right hMx hx0.le
        _ = A1 * x ^ (1 / γ + 1) := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
        _ ≤ A1 * x ^ e := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) hA1.le
            rw [hedef]
            have : 0 ≤ (D : ℝ) / γ := by positivity
            linarith
    have h5 := hxpow e he.le
    have h6 := mul_le_mul h4 h3 (by linarith) (mul_pos hA1 (Real.rpow_pos_of_pos hx0 e)).le
    rw [h2] at h1
    linarith
  have hYx : (Y : ℝ) ≤ A2 * x ^ e := by
    have hY' : (Y : ℝ) = P + (2 * N + 1) := by rw [hYdef]; push_cast; ring
    rw [hY', hA2def]
    linarith [hPx, hNx, hxpow e he.le]
  -- `u ≤ c₁ x^s + 1` by `ln y ≤ y^t / t`.
  have hu : (u : ℝ) ≤ c₁ * x ^ s + 1 := by
    have h1 := natLog_le_rpow hYx ht
    have h2 : (A2 * x ^ e) ^ t = A2 ^ t * x ^ s := by
      rw [Real.mul_rpow hA2.le (by positivity), ← Real.rpow_mul hx0.le, het]
    calc (u : ℝ) = Nat.log 2 Y + 1 := by rw [hudef]; push_cast; ring
      _ ≤ (A2 * x ^ e) ^ t / (t * Real.log 2) + 1 := by linarith [h1]
      _ = c₁ * x ^ s + 1 := by rw [h2, hc₁def]; ring
  have hs1 := hxpow s hs.le
  have h3u : (3 * u : ℝ) ≤ A3 * x ^ s := by
    rw [hA3def]
    linarith [hu, hs1]
  have hexp : x ^ (1 / γ) * x ^ s = x ^ (1 / γ') := by
    rw [← Real.rpow_add hx0]
    congr 1
    rw [hsdef]
    ring
  have hn' : (n : ℝ) ≤ 1 + (M : ℝ) * (3 * u) := by
    have : n ≤ 1 + M * (3 * u) :=
      hnle.trans (max_le (Nat.le_add_right 1 _) (Nat.le_add_left _ 1))
    exact_mod_cast this
  have hεpow : ε ^ (-1 / γ') = x ^ (1 / γ') := by
    rw [hxdef, show (-1 / γ') = -(1 / γ') by ring, Real.rpow_neg hε.le,
      Real.div_rpow zero_le_one hε.le, Real.one_rpow]
    exact (one_div _).symm
  rw [hεpow]
  have hx' := hxpow (1 / γ') (by positivity)
  have hprod := mul_le_mul hMx h3u (by positivity)
    (mul_pos hA1 (Real.rpow_pos_of_pos hx0 _)).le
  calc (n : ℝ) ≤ 1 + (M : ℝ) * (3 * u) := hn'
    _ ≤ 1 + (A1 * x ^ (1 / γ)) * (A3 * x ^ s) := by linarith
    _ = 1 + A1 * A3 * x ^ (1 / γ') := by rw [← hexp]; ring
    _ ≤ (1 + A1 * A3) * x ^ (1 / γ') := by linarith

end EffExpLeOpt

open NFTruncationBoundary

/-- **Theorem (Effective Rate and Optimal Exponent)**, `thm:effexp_le_optexp`
(`eq:effexp_le_optexp`): for a nonempty compact `C ⊆ H` and every dictionary `D = (φ_i)`,
`γ_eff(C, D) ≤ γ*(C)`. -/
theorem effExp_le_optExp {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (C : Set H) (hne : C.Nonempty) (hC : IsCompact C) (φ : ℕ → H) :
    effExp 𝕜 C φ ≤ optExp C := by
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  refine sSup_le ?_
  rintro _ ⟨γ, ⟨-, π, hrate⟩, rfl⟩
  -- Every `γ' < γ` is an exponent of `def:CodeLength`.
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hctop : c ≠ ⊤ := ne_top_of_lt hc
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_le
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hcγ : c.toReal < γ := by
    rw [← ENNReal.ofReal_toReal hctop] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hc).1
  rw [← ENNReal.ofReal_toReal hctop]
  exact le_sSup ⟨c.toReal, ⟨hcpos, EffExpLeOpt.hasRate_of_effRate hne hR hcpos hcγ hrate⟩, rfl⟩

end Thesis
