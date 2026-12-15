/-
Corollary (Code Length and Metric Entropy), proofs/08_EllipsoidEntropy.tex,
label `cor:CodeLengthCovering`.
Let `C ⊆ H` be nonempty and compact, and let `ε > 0`.  Then
  `log N(2ε; C) ≤ L(ε, C) ≤ 1 + log N(ε; C)`.
The logarithm is to base `2`.

Lemma (Finiteness of the Tail Sums), proofs/23_InterpolationError.tex,
label `lem:TailSumFinite`, with the tail sum of `def:FarFieldTail`,
  `S_L² = ∑_{ℓ > L} (2ℓ+1) ((σ^TE_ℓ)² + (σ^TM_ℓ)²)`,  `L ∈ ℕ₀`,
and `S_L = ∞` if this series diverges.
Then `S_L` is finite for every `L ∈ ℕ₀`, and `S_L` tends to zero as `L → ∞`.

For the corollary, the space `H` is an arbitrary seminormed additive group, as in
`ThesisLean/CodeLengthCovering.lean`.  Compactness enters the thesis proof only through the
finiteness of `N(ε; C)`, so the Lean statement assumes that `N(ε; C) = K` is finite instead of
compactness; the finiteness of `L(ε, C)` and of `N(2ε; C)` follows from it.  `ε > 0` is not
needed.

For the lemma, the singular values `σ^TE_ℓ` and `σ^TM_ℓ`, `ℓ ∈ ℕ = {1, 2, …}`, of the
far-field operator are arbitrary real sequences (their values at `ℓ = 0` are not used), and
the following results of the thesis are assumed:
  * `thm:FFSingularValues`: the singular values are nonnegative, `σ^TE_ℓ, σ^TM_ℓ ≥ 0`;
  * `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric`): for some `q ∈ (0,1)` there is a
    constant `C_q > 0` with `σ^TE_ℓ ≤ C_q q^ℓ` and `σ^TM_ℓ ≤ C_q q^ℓ` for every `ℓ ∈ ℕ`.
The thesis proof uses `q = 1/2`; the Lean statement allows every `q ∈ (0,1)`.
The tail sum `S_L` takes values in `[0, ∞]`.
-/
import ThesisLean.CodeLengthCovering

open scoped ENNReal Topology
open Filter

namespace Thesis

/-! ### Corollary `cor:CodeLengthCovering` -/

section CodeLengthCovering

variable {H : Type*} [SeminormedAddCommGroup H]

/-- `max {1, ⌈log₂ K⌉} ≤ 1 + log₂ K` for `K ≥ 1`, because `log₂ K ≥ 0` and rounding up
increases a number by less than `1`. -/
theorem CodeLengthTail.max_one_clog_le {K : ℕ} (hK : 1 ≤ K) :
    ((max 1 (Nat.clog 2 K) : ℕ) : ℝ) ≤ 1 + Real.logb 2 (K : ℝ) := by
  have hlog : 0 ≤ Real.logb 2 (K : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hK)
  have hceil : ((Nat.clog 2 K : ℤ) : ℝ) < Real.logb 2 (K : ℝ) + 1 := by
    rw [← ceil_logb_two_natCast]
    exact Int.ceil_lt_add_one _
  push_cast at hceil
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- A nonempty set has covering number at least `1`. -/
theorem CodeLengthTail.one_le_of_coveringNumber_eq {ε : ℝ} {C : Set H} (hC : C.Nonempty)
    {K : ℕ} (hK : coveringNumber ε C = K) : 1 ≤ K := by
  obtain ⟨s, ⟨-, hcov⟩, hcard⟩ := exists_covering_of_coveringNumber_eq hK
  obtain ⟨c, hcs, -⟩ := hcov hC.some hC.some_mem
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨c, hcs⟩

/-- **Corollary (Code Length and Metric Entropy)**, `cor:CodeLengthCovering`
(`eq:CodeLengthCovering`): if `C` is nonempty and `L(ε, C) = ℓ`, `N(ε; C) = K` and
`N(2ε; C) = K₂` are finite, then `log₂ K₂ ≤ ℓ ≤ 1 + log₂ K`.

The proof is that of the thesis: the lower bound is `lem:CodeLengthLower`, and the upper bound
follows from `lem:CodeLengthUpper` and `max {1, ⌈log₂ K⌉} ≤ 1 + log₂ K`. -/
theorem codeLengthCovering {ε : ℝ} {C : Set H} (hC : C.Nonempty) {ℓ K K₂ : ℕ}
    (hℓ : codeLength ε C = ℓ) (hK : coveringNumber ε C = K)
    (hK₂ : coveringNumber (2 * ε) C = K₂) :
    Real.logb 2 (K₂ : ℝ) ≤ ℓ ∧ (ℓ : ℝ) ≤ 1 + Real.logb 2 (K : ℝ) := by
  refine ⟨codeLengthLower hC hℓ hK₂, ?_⟩
  have hup := codeLengthUpper hC hK
  rw [hℓ, Nat.cast_le] at hup
  exact (Nat.cast_le.mpr hup).trans
    (CodeLengthTail.max_one_clog_le (CodeLengthTail.one_le_of_coveringNumber_eq hC hK))

/-- **Corollary (Code Length and Metric Entropy)**, `cor:CodeLengthCovering`, with the
finiteness of `N(ε; C)` as the only assumption besides `C ≠ ∅`: then `L(ε, C)` and `N(2ε; C)`
are finite (by `lem:CodeLengthUpper` and `lem:CodeLengthLower`), and
`log₂ N(2ε; C) ≤ L(ε, C) ≤ 1 + log₂ N(ε; C)`. -/
theorem codeLengthCovering_of_coveringNumber_eq {ε : ℝ} {C : Set H} (hC : C.Nonempty)
    {K : ℕ} (hK : coveringNumber ε C = K) :
    ∃ ℓ K₂ : ℕ, codeLength ε C = ℓ ∧ coveringNumber (2 * ε) C = K₂ ∧
      Real.logb 2 (K₂ : ℝ) ≤ ℓ ∧ (ℓ : ℝ) ≤ 1 + Real.logb 2 (K : ℝ) := by
  obtain ⟨ℓ, hℓ, -⟩ := exists_eq_of_codeLength_le (codeLengthUpper hC hK)
  have hle := coveringNumber_two_mul_le hℓ
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, coveringNumber (2 * ε) C = K₂ :=
    ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle) |>.imp
      fun _ h => h.symm
  exact ⟨ℓ, K₂, hℓ, hK₂, codeLengthCovering hC hℓ hK hK₂⟩

end CodeLengthCovering

/-! ### Lemma `lem:TailSumFinite` -/

section TailSum

/-- The term `(2ℓ+1) ((σ^TE_ℓ)² + (σ^TM_ℓ)²)` of the series `eq:SL`. -/
noncomputable def farFieldTailTerm (σTE σTM : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (2 * (ℓ : ℝ) + 1) * (σTE ℓ ^ 2 + σTM ℓ ^ 2)

/-- The squared tail sum `S_L² = ∑_{ℓ > L} (2ℓ+1) ((σ^TE_ℓ)² + (σ^TM_ℓ)²)` (`eq:SL`) in
`[0, ∞]`, with the degrees `ℓ > L` written as `ℓ = k + L + 1`, `k ∈ ℕ₀`.  A divergent series
of nonnegative terms has the value `∞`, as in the thesis. -/
noncomputable def farFieldTailSumSq (σTE σTM : ℕ → ℝ) (L : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (farFieldTailTerm σTE σTM (k + L + 1))

/-- The tail sum `S_L` (`def:FarFieldTail`): the nonnegative square root of `S_L²`, and `∞`
if the series `eq:SL` diverges. -/
noncomputable def farFieldTailSum (σTE σTM : ℕ → ℝ) (L : ℕ) : ℝ≥0∞ :=
  farFieldTailSumSq σTE σTM L ^ (1 / 2 : ℝ)

/-- The term bound `eq:SLTermBound`:
`(2ℓ+1) ((σ^TE_ℓ)² + (σ^TM_ℓ)²) ≤ 2 C² (2ℓ+1) (q²)^ℓ`. -/
theorem CodeLengthTail.term_le {σTE σTM : ℕ → ℝ} {C q : ℝ} {ℓ : ℕ}
    (hTE0 : 0 ≤ σTE ℓ) (hTM0 : 0 ≤ σTM ℓ)
    (hTE : σTE ℓ ≤ C * q ^ ℓ) (hTM : σTM ℓ ≤ C * q ^ ℓ) :
    farFieldTailTerm σTE σTM ℓ ≤ 2 * C ^ 2 * ((2 * (ℓ : ℝ) + 1) * (q ^ 2) ^ ℓ) := by
  have h1 : σTE ℓ ^ 2 ≤ (C * q ^ ℓ) ^ 2 := pow_le_pow_left₀ hTE0 hTE 2
  have h2 : σTM ℓ ^ 2 ≤ (C * q ^ ℓ) ^ 2 := pow_le_pow_left₀ hTM0 hTM 2
  have hpos : (0 : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by positivity
  have hsq : (C * q ^ ℓ) ^ 2 = C ^ 2 * (q ^ 2) ^ ℓ := by ring
  calc farFieldTailTerm σTE σTM ℓ
      ≤ (2 * (ℓ : ℝ) + 1) * ((C * q ^ ℓ) ^ 2 + (C * q ^ ℓ) ^ 2) := by
        unfold farFieldTailTerm; gcongr
    _ = 2 * C ^ 2 * ((2 * (ℓ : ℝ) + 1) * (q ^ 2) ^ ℓ) := by rw [hsq]; ring

/-- The majorant `(2ℓ+1) r^ℓ` with `0 ≤ r < 1` is summable (the thesis uses the ratio test). -/
theorem CodeLengthTail.summable_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun ℓ : ℕ => (2 * (ℓ : ℝ) + 1) * r ^ ℓ := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : Summable fun ℓ : ℕ => (ℓ : ℝ) ^ 1 * r ^ ℓ :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h0 : Summable fun ℓ : ℕ => r ^ ℓ := summable_geometric_of_lt_one hr0 hr1
  refine ((h1.mul_left 2).add h0).congr fun ℓ => ?_
  ring

/-- **Lemma (Finiteness of the Tail Sums)**, `lem:TailSumFinite`:
if the singular values are nonnegative (`thm:FFSingularValues`) and decay geometrically,
`σ^TE_ℓ, σ^TM_ℓ ≤ C q^ℓ` for all `ℓ ∈ ℕ` with `C > 0` and `0 < q < 1`
(`cor:FFSingularValuesGeometric`, `eq:FFSVGeometric`), then `S_L < ∞` for every `L ∈ ℕ₀`
and `S_L → 0` as `L → ∞`.

The proof is that of the thesis: the terms of `eq:SL` are bounded by the terms
`2 C² (2ℓ+1) (q²)^ℓ` of a convergent series (`eq:SLTermBound`), and `S_L²` is a remainder
of the convergent series `S_0²`. -/
theorem tailSumFinite {σTE σTM : ℕ → ℝ} {C q : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1)
    (hTE0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σTE ℓ) (hTM0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σTM ℓ)
    (hTE : ∀ ℓ, 1 ≤ ℓ → σTE ℓ ≤ C * q ^ ℓ) (hTM : ∀ ℓ, 1 ≤ ℓ → σTM ℓ ≤ C * q ^ ℓ) :
    (∀ L : ℕ, farFieldTailSum σTE σTM L ≠ ⊤) ∧
      Tendsto (farFieldTailSum σTE σTM) atTop (𝓝 0) := by
  -- The majorant `g ℓ = 2 C² (2ℓ+1) (q²)^ℓ` of `eq:SLTermBound` and its summability.
  set g : ℕ → ℝ := fun ℓ => 2 * C ^ 2 * ((2 * (ℓ : ℝ) + 1) * (q ^ 2) ^ ℓ) with hg
  have hg0 : ∀ ℓ, 0 ≤ g ℓ := fun ℓ => by positivity
  have hgs : Summable g :=
    (CodeLengthTail.summable_majorant (sq_nonneg q)
      (by nlinarith)).mul_left (2 * C ^ 2)
  -- Every `S_L²` is finite, since it is bounded by a remainder of `∑ g`.
  have hsq : ∀ L : ℕ, farFieldTailSumSq σTE σTM L ≠ ⊤ := by
    intro L
    have hgsL : Summable fun k : ℕ => g (k + L + 1) :=
      (summable_nat_add_iff (L + 1)).mpr hgs
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := ∑' k : ℕ, g (k + L + 1))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => hg0 _) hgsL]
    refine tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ k + L + 1 := Nat.le_add_left 1 _
    exact CodeLengthTail.term_le (hTE0 _ h1) (hTM0 _ h1) (hTE _ h1) (hTM _ h1)
  refine ⟨fun L => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hsq L), ?_⟩
  -- `S_L²` is a remainder of the convergent series `S_0²`, so it tends to zero.
  set F : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (farFieldTailTerm σTE σTM (j + 1)) with hF
  have hF0 : ∑' j, F j ≠ ⊤ := by
    have := hsq 0
    simpa [farFieldTailSumSq, hF] using this
  have hlim : Tendsto (farFieldTailSumSq σTE σTM) atTop (𝓝 0) :=
    ENNReal.tendsto_sum_nat_add F hF0
  -- The square root is continuous and maps `0` to `0`.
  have hcont := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hcont
  exact hcont.comp hlim

end TailSum

end Thesis
