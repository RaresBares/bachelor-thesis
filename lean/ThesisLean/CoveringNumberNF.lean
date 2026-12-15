/-
Proposition (Covering Number of the TE Near Fields), proofs/15_CoveringNumber.tex,
label `prop:CoveringNumber`.

Let `a, k, Z ∈ ℝ_{>0}`, `R ∈ ℝ` with `R ≥ a`, `ρ = a/R`, and assume that for every `ℓ ∈ ℕ`
  `σ^TE_ℓ = C^TE ℓ^{-3/2} ρ^ℓ`,  `C^TE = Z k a^{3/2} / (2√2)`.
Then the volume estimate (`def:VolumeHeuristic`) of the covering number `N(ε)` of the set of TE
near fields on `S_R` (`def:NearFieldSets`) is, to leading order as `ε → 0`,
  `log N(ε) ≈ (1/3) log³(C^TE/ε) / log²(R/a)`,  `R > a`,
  `log N(ε) ≈ c (C^TE/ε)^{4/3}`,               `R = a`              (`eq:CoveringNumber`),
with a constant `c ∈ ℝ_{>0}`.

Proposition (Covering Number of the TM Near Fields), proofs/15_CoveringNumber.tex,
label `prop:CoveringNumberTM`.

Let `R ≥ a`, `ρ = a/R`, and assume that for every `ℓ ∈ ℕ`
  `σ^TM_ℓ = C^TM ℓ^{1/2} ρ^ℓ`,  `C^TM = Z √a / (√2 k R)`.
For `R > a`, let `q ∈ (a/R, 1)`.  Then, with a constant `C_q ∈ ℝ_{>0}` that depends on `q`, the
volume estimate of the covering number `N(ε)` of the set of TM near fields on `S_R` is, to leading
order as `ε → 0`,
  `log N(ε) ≲ (1/3) log³(C_q/ε) / log²(1/q)`,  `R > a`,
  `log N(ε) = ∞`,                             `R = a`              (`eq:CoveringNumberTM`).

The logarithm `log` is to base `2` (`Real.logb 2`).

Formalization.
* `def:NearFieldSets`: the set of `s` near fields is the ellipsoid with the semi axes `σ^s_ℓ`
  along `u^s_{ℓm}`, `(ℓ, m) ∈ Λ = {(ℓ, m) ∈ ℕ × ℤ : |m| ≤ ℓ}`, `ℕ = {1, 2, …}`.  The volume
  estimate depends only on the semi axes, so the set is represented by its family of semi axes
  `nfSemiAxes σ : Λ → ℝ`, `(ℓ, m) ↦ σ_ℓ` (the directions `u^s_{ℓm}` do not enter).
* `def:VolumeHeuristic` (`eq:VolumeHeuristic`): `volumeLogEstimate τ ε ∈ [0, ∞]` is the sum
  `∑_{n : τ_n > ε} log(2τ_n/ε)` over all semi axes, an `ℝ≥0∞`-valued sum, so that it is `∞`
  exactly as in the thesis if infinitely many semi axes exceed `ε` (each term is `> 1`).  The
  sign `≈` of the definition is not a mathematical statement: the propositions are statements
  about this sum, the "volume estimate of `log N(ε)`".  The covering number itself
  (`def:CoveringNumber`) does not enter, and no bound of `cor:EllipsoidEntropy`
  (`lem:EllipsoidLower`, `lem:EllipsoidUpper`) is used by the derivations.
* `≈` "to leading order as `ε → 0`" is the asymptotic equivalence `~[𝓝[>] 0]`
  (`Asymptotics.IsEquivalent`, quotient tends to `1`), and the volume estimate is shown to be
  finite for every `ε > 0` (so that its real value `toReal` is the sum).
* `≲` "estimated upper bound to leading order" is: for every `δ > 0`, eventually as `ε → 0`,
  `log N(ε) ≤ (1 + δ) · (1/3) log³(C_q/ε) / log²(1/q)`.
* For `R = a` the constant is the one defined in the derivation,
  `c = log 2 + 3 ∫₀¹ s log(1/s) ds` (`cBoundary`); it is shown that `c = 1 + 3/(4 ln 2) > 0`.
* For `R > a` (TM) the constant is the one defined in the derivation,
  `C_q = C^TM max_{ℓ ≥ 1} ℓ^{1/2} (ρ/q)^ℓ` (`cq`, as a supremum over `ℓ ∈ ℕ₀`; the term for
  `ℓ = 0` is `0` and does not change it).  The existence of the maximum (boundedness) is proved
  from `lem:ExpBeatsPower` in its Lean form `expBeatsPower` (with `M = ℓ²`).
* The assumption "`σ^s_ℓ` equals its asymptotic form for every `ℓ ∈ ℕ`" is the hypothesis `hσ`
  of the propositions themselves (for every `ℓ ≥ 1`).  `lem:NFClassDegreeSum` enters through the
  count `card_orders` (`ThesisLean/DegreeSum.lean`) of the `2ℓ+1` orders of the degree `ℓ`.

Assumptions.  None beyond the hypotheses of the two propositions: no thesis result without Lean
proof and no formula of Olver et al. is assumed.  The derivations of the thesis (replacing sums
by integrals, omitting `ℓ^{-3/2}` "to leading order") are replaced by rigorous two-sided bounds:
* `R > a`, TE: with `λ = log(R/a)`, `L = log(C^TE/ε)/λ` (`eq:CoveringThresholdTE`) and
  `L' = L - (3/(2λ)) log L`,
    `λ (L'-1)² L'/3 ≤ log N(ε) ≤ (1 + λL) L (L+2) - λ (L-1) L (4L+1)/6`,
  both sides `∼ λ L³/3 = (1/3) log³(C^TE/ε)/log²(R/a)`;
* `R = a`, TE: with `L = (C^TE/ε)^{2/3}` (`eq:CoveringThresholdTEBoundary`) and
  `κ = 3/(2 ln 2)`, the sum is bounded via `F(x) = x² ln x/2 - x²/4` (mean value theorem) by
    `L² - 1 + κ(L²/2 - (L+1)²/L - ln L - 1/2 - L ln L) ≤ log N(ε) ≤ L(L+2) + κ(2L ln L + L + L²/2)`,
  both sides `∼ (1 + κ/2) L² = c (C^TE/ε)^{4/3}`;
* `R > a`, TM: `σ^TM_ℓ ≤ C_q q^ℓ` and the upper bound of the TE case with `q` in place of `ρ`;
* `R = a`, TM: every degree `ℓ > (ε/C^TM)²` contributes at least `1`.
-/
import ThesisLean.ExpBeatsPower
import ThesisLean.DegreeSum

open Filter Topology Asymptotics Finset
open scoped ENNReal

namespace Thesis

namespace NFCovering

/-! ### The volume estimate and the sets of near fields -/

/-- The index set `Λ = {(ℓ, m) ∈ ℕ × ℤ : |m| ≤ ℓ}` with `ℕ = {1, 2, …}` of the semi axes of the
sets of near fields (`def:NearFieldSets`). -/
def nfIndexSet : Set (Σ _ : ℕ, ℤ) := {p | 1 ≤ p.1 ∧ |p.2| ≤ p.1}

/-- The semi axes of the set of `s` near fields on `S_R` (`def:NearFieldSets`): the semi axis
along `u^s_{ℓm}` is `σ^s_ℓ`, so that every degree `ℓ` contributes `2ℓ+1` semi axes. -/
def nfSemiAxes (σ : ℕ → ℝ) (p : nfIndexSet) : ℝ := σ p.1.1

/-- The logarithm to base `2` of the volume estimate (`def:VolumeHeuristic`,
`eq:VolumeHeuristic`) of the covering number of an ellipsoid with semi axes `τ`:
`log N(ε) ≈ ∑_{n : τ_n > ε} log(2 τ_n / ε) ∈ [0, ∞]`, which is `∞` if infinitely many semi
axes are larger than `ε`. -/
noncomputable def volumeLogEstimate {ι : Type*} (τ : ι → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∑' n, if ε < τ n then ENNReal.ofReal (Real.logb 2 (2 * τ n / ε)) else 0

/-- The contribution of the degree `ℓ` to the sum `eq:VolumeHeuristic`:
`(2ℓ+1) log(2σ_ℓ/ε)` if `σ_ℓ > ε`, and `0` otherwise. -/
noncomputable def degTerm (σ : ℕ → ℝ) (ε : ℝ) (ℓ : ℕ) : ℝ :=
  if ε < σ ℓ then (2 * ℓ + 1) * Real.logb 2 (2 * σ ℓ / ε) else 0

theorem logb_two_mul_div_pos {s ε : ℝ} (hε : 0 < ε) (h : ε < s) :
    1 < Real.logb 2 (2 * s / ε) := by
  rw [Real.lt_logb_iff_rpow_lt one_lt_two (by have := hε.trans h; positivity), Real.rpow_one,
    lt_div_iff₀ hε]
  linarith

theorem degTerm_nonneg (σ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) : 0 ≤ degTerm σ ε ℓ := by
  unfold degTerm
  split_ifs with h
  · exact mul_nonneg (by positivity) (zero_le_one.trans (logb_two_mul_div_pos hε h).le)
  · exact le_rfl

/-- Grouping the semi axes by their degree: every degree `ℓ ≥ 1` contributes `2ℓ+1` equal
terms (`card_orders`). -/
theorem volumeLogEstimate_eq_tsum (σ : ℕ → ℝ) (ε : ℝ) :
    volumeLogEstimate (nfSemiAxes σ) ε =
      ∑' ℓ : ℕ, if 1 ≤ ℓ then ENNReal.ofReal (degTerm σ ε ℓ) else 0 := by
  unfold volumeLogEstimate nfSemiAxes
  rw [tsum_subtype nfIndexSet
    (fun p : Σ _ : ℕ, ℤ => if ε < σ p.1 then ENNReal.ofReal (Real.logb 2 (2 * σ p.1 / ε))
      else 0), tsum_sigma']
  congr 1
  funext ℓ
  by_cases hℓ : 1 ≤ ℓ
  · rw [ite_eq_left hℓ, tsum_eq_sum (s := Icc (-(ℓ : ℤ)) ℓ)]
    · rw [sum_congr rfl (g := fun _ => if ε < σ ℓ then
          ENNReal.ofReal (Real.logb 2 (2 * σ ℓ / ε)) else 0)]
      · rw [sum_const, card_orders, nsmul_eq_mul, degTerm]
        split_ifs with h
        · rw [ENNReal.ofReal_mul (by positivity)]
          norm_cast
        · simp
      · intro m hm
        have : (⟨ℓ, m⟩ : Σ _ : ℕ, ℤ) ∈ nfIndexSet := by
          simp only [mem_Icc] at hm
          exact ⟨hℓ, abs_le.mpr hm⟩
        rw [Set.indicator_of_mem this]
    · intro m hm
      apply Set.indicator_of_notMem
      intro h
      apply hm
      rw [mem_Icc]
      exact abs_le.mp h.2
  · rw [ite_eq_right hℓ]
    refine tsum_eq_zero_iff.mpr fun m => Set.indicator_of_notMem
      (fun (h : (⟨ℓ, m⟩ : Σ _ : ℕ, ℤ) ∈ nfIndexSet) => hℓ h.1) _

/-- If no semi axis of degree larger than `n` exceeds `ε`, the volume estimate is the finite
sum of the contributions of the degrees `1, …, n`. -/
theorem volumeLogEstimate_eq_sum (σ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (htail : ∀ ℓ : ℕ, n < ℓ → σ ℓ ≤ ε) :
    volumeLogEstimate (nfSemiAxes σ) ε = ENNReal.ofReal (∑ ℓ ∈ Icc 1 n, degTerm σ ε ℓ) := by
  rw [volumeLogEstimate_eq_tsum σ ε, tsum_eq_sum (s := Icc 1 n)]
  · rw [ENNReal.ofReal_sum_of_nonneg fun ℓ _ => degTerm_nonneg σ hε ℓ]
    exact sum_congr rfl fun ℓ hℓ => ite_eq_left (mem_Icc.mp hℓ).1
  · intro ℓ hℓ
    rw [mem_Icc, not_and_or, not_le, not_le] at hℓ
    rcases hℓ with h | h
    · rw [ite_eq_right (by omega)]
    · rw [degTerm, ite_eq_right (not_lt.mpr (htail ℓ h))]
      simp

theorem toReal_volumeLogEstimate (σ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (htail : ∀ ℓ : ℕ, n < ℓ → σ ℓ ≤ ε) :
    volumeLogEstimate (nfSemiAxes σ) ε ≠ ⊤ ∧
      (volumeLogEstimate (nfSemiAxes σ) ε).toReal = ∑ ℓ ∈ Icc 1 n, degTerm σ ε ℓ := by
  rw [volumeLogEstimate_eq_sum σ hε n htail]
  exact ⟨ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sum_nonneg fun ℓ _ => degTerm_nonneg σ hε ℓ)⟩

/-! ### Closed forms of finite sums -/

/-- `∑_{ℓ=1}^n (2ℓ+1)(A - Bℓ) = A n(n+2) - B n(n+1)(4n+5)/6`. -/
theorem sum_odd_affine (A B : ℝ) (n : ℕ) :
    ∑ ℓ ∈ Icc 1 n, (2 * (ℓ : ℝ) + 1) * (A - B * ℓ) =
      A * (n * (n + 2)) - B * (n * (n + 1) * (4 * n + 5) / 6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- `∑_{ℓ=1}^n 2ℓ(A - ℓ) = n(n+1)(A - (2n+1)/3)`. -/
theorem sum_two_mul_sub (A : ℝ) (n : ℕ) :
    ∑ ℓ ∈ Icc 1 n, 2 * (ℓ : ℝ) * (A - ℓ) = n * (n + 1) * (A - (2 * n + 1) / 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring


/-! ### Geometric bound on the semi axes (Case 1 of both derivations) -/

theorem lam_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < Real.logb 2 (1 / q) :=
  Real.logb_pos one_lt_two (by rw [one_div]; exact (one_lt_inv₀ hq0).mpr hq1)

/-- `log(C q^ℓ / ε) = λ (L - ℓ)` with `λ = log(1/q)` and the threshold `L = log(C/ε)/λ`
(`eq:CoveringThresholdTE`). -/
theorem logb_geom {C q ε : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) (x : ℕ) :
    Real.logb 2 (C * q ^ x / ε) =
      Real.logb 2 (1 / q) * (Real.logb 2 (C / ε) / Real.logb 2 (1 / q) - x) := by
  have hl := lam_pos hq0 hq1
  rw [mul_sub, mul_div_cancel₀ _ hl.ne', mul_div_right_comm,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, one_div, Real.logb_inv]
  ring

/-- `log(2x) = 1 + log x` for `x > 0`. -/
theorem logb_two_mul {x : ℝ} (hx : 0 < x) : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
  rw [Real.logb_mul two_ne_zero hx.ne', Real.logb_self_eq_one one_lt_two]

/-- If `σ_ℓ ≤ C q^ℓ`, no semi axis of degree larger than `⌊L⌋` exceeds `ε`. -/
theorem geom_tail {σ : ℕ → ℝ} {C q ε : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ ≤ C * q ^ ℓ) (ℓ : ℕ)
    (hℓ : ⌊Real.logb 2 (C / ε) / Real.logb 2 (1 / q)⌋₊ < ℓ) : σ ℓ ≤ ε := by
  have hL := Nat.lt_of_floor_lt hℓ
  have h1 : Real.logb 2 (C * q ^ ℓ / ε) < 0 := by
    rw [logb_geom hC hq0 hq1 hε]
    exact mul_neg_of_pos_of_neg (lam_pos hq0 hq1) (by linarith)
  rw [Real.logb_neg_iff one_lt_two (by positivity), div_lt_one hε] at h1
  exact (hσ ℓ (by omega)).trans h1.le

/-- The upper bound `U(L) = (1 + λL) L (L+2) - λ (L-1) L (4L+1)/6` of the sum. -/
noncomputable def upperGeom (lam L : ℝ) : ℝ :=
  (1 + lam * L) * (L * (L + 2)) - lam * ((L - 1) * L * (4 * L + 1) / 6)

/-- If `σ_ℓ ≤ C q^ℓ` and `L ≥ 1`, the sum `eq:VolumeHeuristic` is at most `U(L)`: each degree
`ℓ < L` contributes at most `(2ℓ+1)(1 + λ(L - ℓ))`. -/
theorem geom_upper {σ : ℕ → ℝ} {C q ε : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ ≤ C * q ^ ℓ)
    (hL : 1 ≤ Real.logb 2 (C / ε) / Real.logb 2 (1 / q)) :
    ∑ ℓ ∈ Icc 1 ⌊Real.logb 2 (C / ε) / Real.logb 2 (1 / q)⌋₊, degTerm σ ε ℓ ≤
      upperGeom (Real.logb 2 (1 / q)) (Real.logb 2 (C / ε) / Real.logb 2 (1 / q)) := by
  set lam := Real.logb 2 (1 / q) with hlam_def
  set L := Real.logb 2 (C / ε) / lam with hL_def
  have hlam : 0 < lam := lam_pos hq0 hq1
  set n := ⌊L⌋₊ with hn_def
  have hn1 : (n : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hn2 : L < n + 1 := Nat.lt_floor_add_one L
  calc ∑ ℓ ∈ Icc 1 n, degTerm σ ε ℓ
      ≤ ∑ ℓ ∈ Icc 1 n, (2 * (ℓ : ℝ) + 1) * ((1 + lam * L) - lam * ℓ) := by
        refine sum_le_sum fun ℓ hℓ => ?_
        have hℓn : (ℓ : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hℓ).2
        unfold degTerm
        split_ifs with h
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hs : 0 < σ ℓ := hε.trans h
          calc Real.logb 2 (2 * σ ℓ / ε) ≤ Real.logb 2 (2 * (C * q ^ ℓ / ε)) := by
                refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
                rw [← mul_div_assoc]
                gcongr
                exact hσ ℓ (mem_Icc.mp hℓ).1
            _ = 1 + lam * L - lam * ℓ := by
                rw [logb_two_mul (by positivity), logb_geom hC hq0 hq1 hε]
                ring
        · have : 0 ≤ lam * (L - ℓ) := mul_nonneg hlam.le (by linarith)
          nlinarith
    _ = (1 + lam * L) * (n * (n + 2)) - lam * (n * (n + 1) * (4 * n + 5) / 6) :=
        sum_odd_affine _ _ _
    _ ≤ upperGeom lam L := by
        unfold upperGeom
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h0 : (n : ℝ) * (n + 2) ≤ L * (L + 2) :=
          mul_le_mul hn1 (by linarith) (by positivity) (by linarith)
        have h1 : (L - 1) * L ≤ n * (n + 1) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        have h2 : (L - 1) * L * (4 * L + 1) ≤ n * (n + 1) * (4 * n + 5) :=
          mul_le_mul h1 (by linarith) (by nlinarith) (by positivity)
        have hA : 0 ≤ 1 + lam * L := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hlam.le, mul_le_mul_of_nonneg_left h0 hA]

/-- `U(L) / (λ L³/3) → 1` as `L → ∞`: the cubic term is the leading one. -/
theorem tendsto_upperGeom {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun L => upperGeom lam L / (lam * L ^ 3 / 3)) atTop (𝓝 1) := by
  have hx : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have key : Tendsto (fun L : ℝ => 3 / lam * ((L⁻¹ + lam) * (1 + 2 * L⁻¹)) -
      (1 - L⁻¹) * (4 + L⁻¹) / 2) atTop
      (𝓝 (3 / lam * ((0 + lam) * (1 + 2 * 0)) - (1 - 0) * (4 + 0) / 2)) :=
    (((hx.add tendsto_const_nhds).mul (tendsto_const_nhds.add (hx.const_mul 2))).const_mul _).sub
      (((tendsto_const_nhds.sub hx).mul (tendsto_const_nhds.add hx)).div_const 2)
  rw [show (3 / lam * ((0 + lam) * (1 + 2 * 0)) - (1 - 0) * (4 + 0) / 2 : ℝ) = 1 by
    field_simp; ring] at key
  refine key.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
  unfold upperGeom
  field_simp
  ring

/-- The threshold `L(ε) = log(C/ε)/λ` tends to `∞` as `ε → 0`. -/
theorem tendsto_threshold {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam) :
    Tendsto (fun ε => Real.logb 2 (C / ε) / lam) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun ε : ℝ => C / ε) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hC).congr fun ε => by rw [div_eq_mul_inv]
  exact ((Real.tendsto_logb_atTop one_lt_two).comp h).atTop_div_const hlam

/-- `log L / L → 0` as `L → ∞`. -/
theorem tendsto_logb_div_self : Tendsto (fun L : ℝ => Real.logb 2 L / L) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).div_const (Real.log 2)
  rw [zero_div] at h
  refine h.congr fun L => ?_
  simp only [id, Real.logb]
  ring

theorem tendsto_log_div_self : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-! ### Case 1 of `prop:CoveringNumber`: the lower bound -/

/-- The lower bound `V(L) = λ (L'-1)² L' / 3` with `L' = L - (3/(2λ)) log L`: the threshold
`L` lowered by the factor `ℓ^{-3/2}`. -/
noncomputable def lowerTE (lam L : ℝ) : ℝ :=
  lam * (L - 3 / (2 * lam) * Real.logb 2 L - 1) ^ 2 * (L - 3 / (2 * lam) * Real.logb 2 L) / 3

/-- If `σ_ℓ = C ℓ^{-3/2} ρ^ℓ`, `L ≥ 1` and `L' ≥ 1`, the sum `eq:VolumeHeuristic` is at least
`V(L)`: each degree `ℓ ≤ L'` contributes at least `2ℓ λ (L' - ℓ)`. -/
theorem te_lower {σ : ℕ → ℝ} {C ρ ε : ℝ} (hC : 0 < C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε : 0 < ε) (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = C * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * ρ ^ ℓ)
    (hL : 1 ≤ Real.logb 2 (C / ε) / Real.logb 2 (1 / ρ))
    (hL' : 1 ≤ Real.logb 2 (C / ε) / Real.logb 2 (1 / ρ) - 3 / (2 * Real.logb 2 (1 / ρ)) *
      Real.logb 2 (Real.logb 2 (C / ε) / Real.logb 2 (1 / ρ))) :
    lowerTE (Real.logb 2 (1 / ρ)) (Real.logb 2 (C / ε) / Real.logb 2 (1 / ρ)) ≤
      ∑ ℓ ∈ Icc 1 ⌊Real.logb 2 (C / ε) / Real.logb 2 (1 / ρ)⌋₊, degTerm σ ε ℓ := by
  set lam := Real.logb 2 (1 / ρ) with hlam_def
  set L := Real.logb 2 (C / ε) / lam with hL_def
  set L' := L - 3 / (2 * lam) * Real.logb 2 L with hL'_def
  have hlam : 0 < lam := lam_pos hρ0 hρ1
  have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg one_lt_two hL
  have hLL' : L' ≤ L := by
    have : 0 ≤ 3 / (2 * lam) * Real.logb 2 L := mul_nonneg (by positivity) hlogL
    linarith
  set n := ⌊L'⌋₊ with hn_def
  have hn1 : (n : ℝ) ≤ L' := Nat.floor_le (by linarith)
  have hn2 : L' < n + 1 := Nat.lt_floor_add_one L'
  have hnN : n ≤ ⌊L⌋₊ := Nat.floor_le_floor hLL'
  calc lowerTE lam L
      = lam * (((L' - 1) * L') * ((L' - 1) / 3)) := by unfold lowerTE; ring
    _ ≤ lam * ((n * (n + 1)) * (L' - (2 * n + 1) / 3)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by linarith) (by positivity))
          hlam.le
        · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
        · linarith
    _ = ∑ ℓ ∈ Icc 1 n, lam * (2 * (ℓ : ℝ) * (L' - ℓ)) := by
        rw [← mul_sum, sum_two_mul_sub]
    _ ≤ ∑ ℓ ∈ Icc 1 n, degTerm σ ε ℓ := by
        refine sum_le_sum fun ℓ hℓ => ?_
        have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
        have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
        have hℓn : (ℓ : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hℓ).2
        have hσpos : 0 < σ ℓ := by rw [hσ ℓ hℓ1]; positivity
        -- `log(σ_ℓ/ε) = λ(L - ℓ) - (3/2) log ℓ ≥ λ(L' - ℓ) ≥ 0`.
        have hX : lam * (L' - ℓ) ≤ Real.logb 2 (σ ℓ / ε) := by
          have e1 : σ ℓ / ε = (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * (C * ρ ^ ℓ / ε) := by
            rw [hσ ℓ hℓ1]; ring
          rw [e1, Real.logb_mul (by positivity) (by positivity),
            Real.logb_rpow_eq_mul_logb_of_pos (by positivity), logb_geom hC hρ0 hρ1 hε]
          have h1 : Real.logb 2 ℓ ≤ Real.logb 2 L :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
          have h2 : lam * (L' - ℓ) = lam * (L - ℓ) - 3 / 2 * Real.logb 2 L := by
            rw [hL'_def]; field_simp; ring
          rw [h2]
          linarith
        have hY : 0 ≤ lam * (L' - ℓ) := mul_nonneg hlam.le (by linarith)
        unfold degTerm
        split_ifs with h
        · rw [mul_div_assoc, logb_two_mul (div_pos hσpos hε)]
          nlinarith
        · have : Real.logb 2 (σ ℓ / ε) ≤ 0 :=
            Real.logb_nonpos one_lt_two (div_pos hσpos hε).le
              ((div_le_one hε).mpr (not_lt.mp h))
          nlinarith
    _ ≤ ∑ ℓ ∈ Icc 1 ⌊L⌋₊, degTerm σ ε ℓ :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hnN)
          fun ℓ _ _ => degTerm_nonneg σ hε ℓ

/-- `V(L) / (λ L³/3) → 1` as `L → ∞`, since `log L / L → 0`. -/
theorem tendsto_lowerTE {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun L => lowerTE lam L / (lam * L ^ 3 / 3)) atTop (𝓝 1) := by
  have hx : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hy := tendsto_logb_div_self
  have key : Tendsto (fun L : ℝ => (1 - 3 / (2 * lam) * (Real.logb 2 L / L) - L⁻¹) ^ 2 *
      (1 - 3 / (2 * lam) * (Real.logb 2 L / L))) atTop
      (𝓝 ((1 - 3 / (2 * lam) * 0 - 0) ^ 2 * (1 - 3 / (2 * lam) * 0))) :=
    (((tendsto_const_nhds.sub (hy.const_mul _)).sub hx).pow 2).mul
      (tendsto_const_nhds.sub (hy.const_mul _))
  rw [show ((1 - 3 / (2 * lam) * 0 - 0) ^ 2 * (1 - 3 / (2 * lam) * 0) : ℝ) = 1 by ring] at key
  refine key.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
  unfold lowerTE
  field_simp

/-- Eventually as `L → ∞`, both `L ≥ 1` and `L' = L - μ log L ≥ 1`. -/
theorem eventually_thresholds {μ : ℝ} :
    ∀ᶠ L in atTop, 1 ≤ L ∧ 1 ≤ L - μ * Real.logb 2 L := by
  have h := tendsto_logb_div_self.const_mul μ
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 2] with L h1 h2
  refine ⟨by linarith, ?_⟩
  have e : μ * Real.logb 2 L = μ * (Real.logb 2 L / L) * L := by field_simp
  nlinarith

/-! ### The constants -/

/-- The constant `C^TE = Z k a^{3/2} / (2√2)` of `prop:CoveringNumber`. -/
noncomputable def cTE (Z k a : ℝ) : ℝ := Z * k * a ^ ((3 : ℝ) / 2) / (2 * √2)

/-- The constant `C^TM = Z √a / (√2 k R)` of `prop:CoveringNumberTM`. -/
noncomputable def cTM (Z k a R : ℝ) : ℝ := Z * √a / (√2 * k * R)

theorem cTE_pos {Z k a : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) : 0 < cTE Z k a := by
  unfold cTE; have : 0 < √(2 : ℝ) := by positivity
  positivity

theorem cTM_pos {Z k a R : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) (hR : 0 < R) :
    0 < cTM Z k a R := by
  unfold cTM; have : 0 < √(2 : ℝ) := by positivity
  have : 0 < √a := Real.sqrt_pos.mpr ha
  positivity

/-- **Case 1 of Proposition (Covering Number of the TE Near Fields)**, `prop:CoveringNumber`,
first line of `eq:CoveringNumber`: for `R > a` and `σ^TE_ℓ = C^TE ℓ^{-3/2} ρ^ℓ`, the volume
estimate is finite and
`log N(ε) ∼ (1/3) log³(C^TE/ε) / log²(R/a)` as `ε → 0`. -/
theorem coveringNumberTE_out {Z k a R : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) (hR : a < R)
    (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTE Z k a * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * (a / R) ^ ℓ) :
    (∀ ε : ℝ, 0 < ε → volumeLogEstimate (nfSemiAxes σ) ε ≠ ⊤) ∧
      (fun ε => (volumeLogEstimate (nfSemiAxes σ) ε).toReal) ~[𝓝[>] 0]
        fun ε => 1 / 3 * Real.logb 2 (cTE Z k a / ε) ^ 3 / Real.logb 2 (R / a) ^ 2 := by
  set C := cTE Z k a with hC_def
  have hC : 0 < C := cTE_pos hZ hk ha
  set ρ := a / R with hρ_def
  have hρ0 : 0 < ρ := div_pos ha (ha.trans hR)
  have hρ1 : ρ < 1 := (div_lt_one (ha.trans hR)).mpr hR
  set lam := Real.logb 2 (1 / ρ) with hlam_def
  have hlam : 0 < lam := lam_pos hρ0 hρ1
  have hlamR : Real.logb 2 (R / a) = lam := by rw [hlam_def, hρ_def, one_div_div]
  -- `σ_ℓ ≤ C ρ^ℓ`, since `ℓ^{-3/2} ≤ 1`.
  have hle : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ ≤ C * ρ ^ ℓ := by
    intro ℓ hℓ
    rw [hσ ℓ hℓ]
    have hx : (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hℓ) (by norm_num)
    have hρl : 0 < ρ ^ ℓ := pow_pos hρ0 ℓ
    calc C * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * ρ ^ ℓ ≤ C * 1 * ρ ^ ℓ := by gcongr
      _ = C * ρ ^ ℓ := by ring
  have htail := fun ε (hε : 0 < ε) => geom_tail hC hρ0 hρ1 hε hle
  refine ⟨fun ε hε => (toReal_volumeLogEstimate σ hε _ (htail ε hε)).1, ?_⟩
  refine isEquivalent_of_tendsto_one ?_
  set Lf := fun ε : ℝ => Real.logb 2 (C / ε) / lam with hLf
  have hLt : Tendsto Lf (𝓝[>] 0) atTop := tendsto_threshold hC hlam
  have hU := (tendsto_upperGeom hlam).comp hLt
  have hV := (tendsto_lowerTE hlam).comp hLt
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 1 ≤ Lf ε ∧
      1 ≤ Lf ε - 3 / (2 * lam) * Real.logb 2 (Lf ε) :=
    (eventually_mem_nhdsWithin).and (hLt.eventually eventually_thresholds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hV hU ?_ ?_
  · filter_upwards [hev] with ε ⟨hε, h1, h2⟩
    have hT : 1 / 3 * Real.logb 2 (C / ε) ^ 3 / Real.logb 2 (R / a) ^ 2 =
        lam * Lf ε ^ 3 / 3 := by
      rw [hlamR, hLf]; field_simp
    have hTpos : 0 < lam * Lf ε ^ 3 / 3 := by
      have : 0 < Lf ε := by linarith
      positivity
    simp only [Function.comp_apply, Pi.div_apply]
    rw [hT, (toReal_volumeLogEstimate σ hε _ (htail ε hε)).2]
    exact div_le_div_of_nonneg_right (te_lower hC hρ0 hρ1 hε hσ h1 h2) hTpos.le
  · filter_upwards [hev] with ε ⟨hε, h1, h2⟩
    have hT : 1 / 3 * Real.logb 2 (C / ε) ^ 3 / Real.logb 2 (R / a) ^ 2 =
        lam * Lf ε ^ 3 / 3 := by
      rw [hlamR, hLf]; field_simp
    have hTpos : 0 < lam * Lf ε ^ 3 / 3 := by
      have : 0 < Lf ε := by linarith
      positivity
    simp only [Function.comp_apply, Pi.div_apply]
    rw [hT, (toReal_volumeLogEstimate σ hε _ (htail ε hε)).2]
    exact div_le_div_of_nonneg_right (geom_upper hC hρ0 hρ1 hε hle h1) hTpos.le

/-! ### Case 2 of `prop:CoveringNumber`: `R = a` -/

/-- An antiderivative of `x log x`: `F(x) = x² log x / 2 - x²/4`. -/
noncomputable def antiF (x : ℝ) : ℝ := x ^ 2 * Real.log x / 2 - x ^ 2 / 4

theorem hasDerivAt_antiF {t : ℝ} (ht : 0 < t) : HasDerivAt antiF (t * Real.log t) t := by
  have h1 := ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht.ne')).div_const 2
  have h2 := (hasDerivAt_pow 2 t).div_const 4
  refine (h1.sub h2).congr_deriv ?_
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

theorem continuous_antiF : Continuous antiF := by
  have : antiF = fun x => x * (x * Real.log x) / 2 - x ^ 2 / 4 := by
    funext x; unfold antiF; ring
  rw [this]
  exact ((continuous_id.mul Real.continuous_mul_log).div_const 2).sub
    ((continuous_pow 2).div_const 4)

/-- For `x ≥ 1`: `x log x ≤ F(x+1) - F(x) ≤ (x+1) log(x+1)` (mean value theorem, `x log x` is
increasing on `[1, ∞)`). -/
theorem antiF_step {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x ≤ antiF (x + 1) - antiF x ∧
      antiF (x + 1) - antiF x ≤ (x + 1) * Real.log (x + 1) := by
  obtain ⟨c, hc, hcF⟩ := exists_hasDerivAt_eq_slope antiF (fun t => t * Real.log t)
    (by linarith : x < x + 1) continuous_antiF.continuousOn
    (fun t ht => hasDerivAt_antiF (by linarith [ht.1]))
  rw [show x + 1 - x = 1 by ring, div_one] at hcF
  rw [← hcF]
  have hc1 : x < c := hc.1
  have hc2 : c < x + 1 := hc.2
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  refine ⟨mul_le_mul hc1.le (Real.log_le_log (by linarith) hc1.le) hlx (by linarith),
    mul_le_mul hc2.le (Real.log_le_log (by linarith) hc2.le) ?_ (by linarith)⟩
  exact Real.log_nonneg (by linarith)

/-- `A(n) = ∑_{ℓ=1}^n ℓ log ℓ`. -/
noncomputable def sumLLog (n : ℕ) : ℝ := ∑ ℓ ∈ Icc 1 n, (ℓ : ℝ) * Real.log ℓ

theorem sumLLog_lower (n : ℕ) (hn : 1 ≤ n) : antiF n + 1 / 4 ≤ sumLLog n := by
  induction n, hn using Nat.le_induction with
  | base => simp [sumLLog, antiF]
  | succ n hn ih =>
    rw [sumLLog, sum_Icc_succ_top (by omega), ← sumLLog]
    have h := (antiF_step (by exact_mod_cast hn : (1 : ℝ) ≤ n)).2
    push_cast
    linarith

theorem sumLLog_upper (n : ℕ) : sumLLog n ≤ antiF (n + 1) + 1 / 4 := by
  induction n with
  | zero => simp [sumLLog, antiF]
  | succ n ih =>
    rw [sumLLog, sum_Icc_succ_top (by omega), ← sumLLog]
    have h := (antiF_step (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)] :
      (1 : ℝ) ≤ n + 1)).1
    push_cast
    linarith

/-- The constant `κ = 3 / (2 ln 2)`, so that `(3/2) log x = κ ln x`. -/
noncomputable def kap : ℝ := 3 / (2 * Real.log 2)

theorem kap_pos : 0 < kap := by unfold kap; have := Real.log_pos one_lt_two; positivity

/-- The sum `∑_{ℓ=1}^n (2ℓ+1)(1 + κ(ln L - ln ℓ))` in terms of `A(n)` and `B(n) = ∑ ln ℓ`. -/
theorem sum_boundary (L : ℝ) (n : ℕ) :
    ∑ ℓ ∈ Icc 1 n, (2 * (ℓ : ℝ) + 1) * (1 + kap * (Real.log L - Real.log ℓ)) =
      n * (n + 2) * (1 + kap * Real.log L) -
        kap * (2 * sumLLog n + ∑ ℓ ∈ Icc 1 n, Real.log ℓ) := by
  induction n with
  | zero => simp [sumLLog]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, sumLLog, sumLLog, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega)]
    push_cast
    ring

/-- The upper bound `U₂(L) = L(L+2) + κ(2L ln L + L + L²/2)`. -/
noncomputable def upperBd (L : ℝ) : ℝ := L * (L + 2) + kap * (2 * L * Real.log L + L + L ^ 2 / 2)

/-- The lower bound `V₂(L) = L² - 1 + κ(L²/2 - (L+1)²/L - ln L - 1/2 - L ln L)`. -/
noncomputable def lowerBd (L : ℝ) : ℝ :=
  L ^ 2 - 1 + kap * (L ^ 2 / 2 - (L + 1) ^ 2 / L - Real.log L - 1 / 2 - L * Real.log L)

/-- For `L > 1` and `n = ⌈L⌉ - 1` (the number of degrees `ℓ < L`), the sum lies between `V₂(L)`
and `U₂(L)`. -/
theorem boundary_bounds {L : ℝ} (hL : 1 < L) (n : ℕ) (hn : n + 1 = ⌈L⌉₊) :
    lowerBd L ≤ n * (n + 2) * (1 + kap * Real.log L) -
        kap * (2 * sumLLog n + ∑ ℓ ∈ Icc 1 n, Real.log ℓ) ∧
      n * (n + 2) * (1 + kap * Real.log L) -
        kap * (2 * sumLLog n + ∑ ℓ ∈ Icc 1 n, Real.log ℓ) ≤ upperBd L := by
  have hk := kap_pos
  have hm1 : L ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil L; rw [← hn] at this; exact_mod_cast this
  have hm2 : (n : ℝ) + 1 < L + 1 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L); rw [← hn] at this
    exact_mod_cast this
  have hn1 : 1 ≤ n := by
    have : 1 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hL)
    omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL.le
  have hB0 : 0 ≤ ∑ ℓ ∈ Icc 1 n, Real.log (ℓ : ℝ) :=
    sum_nonneg fun ℓ hℓ => Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hℓ).1)
  have hB1 : ∑ ℓ ∈ Icc 1 n, Real.log (ℓ : ℝ) ≤ n * Real.log L := by
    have : ∑ ℓ ∈ Icc 1 n, Real.log (ℓ : ℝ) ≤ ∑ ℓ ∈ Icc 1 n, Real.log L := by
      refine sum_le_sum fun ℓ hℓ => Real.log_le_log ?_ ?_
      · exact_mod_cast (mem_Icc.mp hℓ).1
      · have : (ℓ : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hℓ).2
        linarith
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul] at this
    simpa using this
  have hAl := sumLLog_lower n hn1
  have hAu := sumLLog_upper n
  unfold antiF at hAl hAu
  constructor
  · -- Lower bound, with `m = n + 1 ∈ [L, L+1)`.
    set m : ℝ := (n : ℝ) + 1 with hm
    have hlm : Real.log m - Real.log L ≤ 1 / L := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < m) (by linarith : 0 < L))
      have : m / L - 1 ≤ 1 / L := by rw [div_sub_one (by linarith), div_le_div_iff_of_pos_right (by linarith)]; linarith
      linarith
    have hm2' : m ^ 2 * (Real.log m - Real.log L) ≤ (L + 1) ^ 2 / L := by
      calc m ^ 2 * (Real.log m - Real.log L) ≤ m ^ 2 * (1 / L) :=
            mul_le_mul_of_nonneg_left hlm (by positivity)
        _ ≤ (L + 1) ^ 2 / L := by
            rw [mul_one_div]; gcongr
    have hbr : L ^ 2 / 2 - (L + 1) ^ 2 / L - Real.log L - 1 / 2 - L * Real.log L ≤
        n * (n + 2) * Real.log L - (m ^ 2 * Real.log m / 2 - m ^ 2 / 4 + 1 / 4) * 2 -
          n * Real.log L := by
      have e : (n : ℝ) * (n + 2) = m ^ 2 - 1 := by rw [hm]; ring
      have h3 : L ^ 2 ≤ m ^ 2 := by nlinarith
      have h4 : (n : ℝ) * Real.log L ≤ L * Real.log L := by nlinarith
      rw [e]
      nlinarith
    have hnn : L ^ 2 - 1 ≤ n * (n + 2) := by nlinarith
    unfold lowerBd
    have key : kap * (L ^ 2 / 2 - (L + 1) ^ 2 / L - Real.log L - 1 / 2 - L * Real.log L) ≤
        kap * (n * (n + 2) * Real.log L - (m ^ 2 * Real.log m / 2 - m ^ 2 / 4 + 1 / 4) * 2 -
          n * Real.log L) := mul_le_mul_of_nonneg_left hbr hk.le
    have hAu' : sumLLog n ≤ m ^ 2 * Real.log m / 2 - m ^ 2 / 4 + 1 / 4 := by
      rw [hm]; exact hAu
    nlinarith [mul_le_mul_of_nonneg_left hAu' hk.le, mul_le_mul_of_nonneg_left hB1 hk.le]
  · -- Upper bound.
    have hln : Real.log L - Real.log n ≤ (L - n) / n := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < L) (by linarith : (0 : ℝ) < n))
      rw [sub_div, div_self (by linarith)]
      exact this
    have h1 : (n : ℝ) ^ 2 * (Real.log L - Real.log n) ≤ L := by
      calc (n : ℝ) ^ 2 * (Real.log L - Real.log n) ≤ n ^ 2 * ((L - n) / n) :=
            mul_le_mul_of_nonneg_left hln (by positivity)
        _ = n * (L - n) := by field_simp
        _ ≤ L := by nlinarith
    have hbr : n * (n + 2) * Real.log L - (n ^ 2 * Real.log n / 2 - n ^ 2 / 4 + 1 / 4) * 2 ≤
        2 * L * Real.log L + L + L ^ 2 / 2 := by
      have h2 : (n : ℝ) * Real.log L ≤ L * Real.log L := by nlinarith
      have h4 : (n : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
      nlinarith
    have hnn : (n : ℝ) * (n + 2) ≤ L * (L + 2) := by nlinarith
    unfold upperBd
    have key := mul_le_mul_of_nonneg_left hbr hk.le
    nlinarith [mul_le_mul_of_nonneg_left hAl hk.le, mul_le_mul_of_nonneg_left hB0 hk.le]

/-- `U₂(L) / L² → 1 + κ/2` as `L → ∞`. -/
theorem tendsto_upperBd : Tendsto (fun L => upperBd L / L ^ 2) atTop (𝓝 (1 + kap / 2)) := by
  have hx : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hy := tendsto_log_div_self
  have key : Tendsto (fun L : ℝ => 1 + 2 * L⁻¹ + kap * (2 * (Real.log L / L) + L⁻¹ + 1 / 2))
      atTop (𝓝 (1 + 2 * 0 + kap * (2 * 0 + 0 + 1 / 2))) :=
    (tendsto_const_nhds.add (hx.const_mul 2)).add
      ((((hy.const_mul 2).add hx).add tendsto_const_nhds).const_mul kap)
  rw [show (1 + 2 * 0 + kap * (2 * 0 + 0 + 1 / 2) : ℝ) = 1 + kap / 2 by ring] at key
  refine key.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
  unfold upperBd
  field_simp

/-- `V₂(L) / L² → 1 + κ/2` as `L → ∞`. -/
theorem tendsto_lowerBd : Tendsto (fun L => lowerBd L / L ^ 2) atTop (𝓝 (1 + kap / 2)) := by
  have hx : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hy := tendsto_log_div_self
  have key : Tendsto (fun L : ℝ => 1 - L⁻¹ ^ 2 + kap * (1 / 2 - L⁻¹ * (1 + L⁻¹) ^ 2 -
      Real.log L / L * L⁻¹ - L⁻¹ ^ 2 / 2 - Real.log L / L)) atTop
      (𝓝 (1 - 0 ^ 2 + kap * (1 / 2 - 0 * (1 + 0) ^ 2 - 0 * 0 - 0 ^ 2 / 2 - 0))) :=
    (tendsto_const_nhds.sub (hx.pow 2)).add
      ((((((tendsto_const_nhds.sub (hx.mul ((tendsto_const_nhds.add hx).pow 2))).sub
        (hy.mul hx)).sub ((hx.pow 2).div_const 2)).sub hy)).const_mul kap)
  rw [show (1 - 0 ^ 2 + kap * (1 / 2 - 0 * (1 + 0) ^ 2 - 0 * 0 - 0 ^ 2 / 2 - 0) : ℝ) =
    1 + kap / 2 by ring] at key
  refine key.congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
  unfold lowerBd
  field_simp

/-- The constant `c = log 2 + 3 ∫₀¹ s log(1/s) ds` of the derivation of `prop:CoveringNumber`
(logarithm to base `2`). -/
noncomputable def cBoundary : ℝ :=
  Real.logb 2 2 + 3 * ∫ s in (0 : ℝ)..1, s * Real.logb 2 (1 / s)

/-- `c = 1 + 3/(4 ln 2) = 1 + κ/2`, since `∫₀¹ s ln s ds = -1/4`. -/
theorem cBoundary_eq : cBoundary = 1 + kap / 2 := by
  have hG : ∫ s in (0 : ℝ)..1, s * Real.log s = -1 / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      continuous_antiF.continuousOn (fun t ht => hasDerivAt_antiF ht.1)
      (Real.continuous_mul_log.intervalIntegrable 0 1)]
    simp [antiF]
    norm_num
  have e : (fun s : ℝ => s * Real.logb 2 (1 / s)) = fun s => -(s * Real.log s) / Real.log 2 := by
    funext s; rw [Real.logb, one_div, Real.log_inv]; ring
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold cBoundary kap
  rw [Real.logb_self_eq_one one_lt_two, e, intervalIntegral.integral_div,
    intervalIntegral.integral_neg, hG]
  field_simp
  ring

theorem cBoundary_pos : 0 < cBoundary := by
  rw [cBoundary_eq]; have := kap_pos; linarith

/-- **Case 2 of Proposition (Covering Number of the TE Near Fields)**, `prop:CoveringNumber`,
second line of `eq:CoveringNumber`: for `R = a` and `σ^TE_ℓ = C^TE ℓ^{-3/2}`, the volume estimate
is finite and `log N(ε) ∼ c (C^TE/ε)^{4/3}` as `ε → 0`, with the constant `c` of the derivation. -/
theorem coveringNumberTE_boundary {Z k a : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a)
    (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTE Z k a * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * (a / a) ^ ℓ) :
    (∀ ε : ℝ, 0 < ε → volumeLogEstimate (nfSemiAxes σ) ε ≠ ⊤) ∧
      (fun ε => (volumeLogEstimate (nfSemiAxes σ) ε).toReal) ~[𝓝[>] 0]
        fun ε => cBoundary * (cTE Z k a / ε) ^ ((4 : ℝ) / 3) := by
  set C := cTE Z k a with hC_def
  have hC : 0 < C := cTE_pos hZ hk ha
  have hσ' : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = C * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro ℓ hℓ; rw [hσ ℓ hℓ, div_self ha.ne', one_pow, mul_one]
  set Lf := fun ε : ℝ => (C / ε) ^ ((2 : ℝ) / 3) with hLf
  -- `σ_ℓ / ε = (L/ℓ)^{3/2}` with the threshold `L = (C/ε)^{2/3}` (`eq:CoveringThresholdTEBoundary`).
  have hratio : ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ →
      σ ℓ / ε = (Lf ε / ℓ) ^ ((3 : ℝ) / 2) := by
    intro ε hε ℓ hℓ
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have e1 : (C / ε) ^ ((2 : ℝ) / 3 * (3 / 2)) = C / ε := by norm_num
    rw [hσ' ℓ hℓ, hLf, Real.div_rpow (by positivity) hl.le, ← Real.rpow_mul (by positivity), e1,
      Real.rpow_neg hl.le]
    field_simp
  -- The degrees `ℓ ≥ ⌈L⌉` have no semi axis larger than `ε`.
  have htail : ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, ⌈Lf ε⌉₊ - 1 < ℓ → σ ℓ ≤ ε := by
    intro ε hε ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := by omega
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    have h1 : Lf ε ≤ ℓ := Nat.ceil_le.mp (by omega)
    have h2 : (Lf ε / ℓ) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hl).mpr h1) (by norm_num)
    rw [← hratio ε hε ℓ hℓ1, div_le_one hε] at h2
    exact h2
  refine ⟨fun ε hε => (toReal_volumeLogEstimate σ hε _ (htail ε hε)).1, ?_⟩
  refine isEquivalent_of_tendsto_one ?_
  have hCe : Tendsto (fun ε : ℝ => C / ε) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop hC).congr fun ε => by rw [div_eq_mul_inv]
  have hLt : Tendsto Lf (𝓝[>] 0) atTop := (tendsto_rpow_atTop (by norm_num)).comp hCe
  have hc : 0 < 1 + kap / 2 := by have := kap_pos; linarith
  have hU := (tendsto_upperBd.comp hLt).div_const (1 + kap / 2)
  have hV := (tendsto_lowerBd.comp hLt).div_const (1 + kap / 2)
  rw [div_self hc.ne'] at hU hV
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 1 < Lf ε :=
    (eventually_mem_nhdsWithin).and (hLt.eventually (eventually_gt_atTop 1))
  -- The volume estimate as the sum of `eq:sum_boundary`, between `V₂(L)` and `U₂(L)`.
  have hS : ∀ ε : ℝ, 0 < ε → 1 < Lf ε →
      lowerBd (Lf ε) ≤ (volumeLogEstimate (nfSemiAxes σ) ε).toReal ∧
        (volumeLogEstimate (nfSemiAxes σ) ε).toReal ≤ upperBd (Lf ε) := by
    intro ε hε hL1
    have hpos : 0 < ⌈Lf ε⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have hn : ⌈Lf ε⌉₊ - 1 + 1 = ⌈Lf ε⌉₊ := by omega
    rw [(toReal_volumeLogEstimate σ hε _ (htail ε hε)).2]
    have hsum : ∑ ℓ ∈ Icc 1 (⌈Lf ε⌉₊ - 1), degTerm σ ε ℓ = ∑ ℓ ∈ Icc 1 (⌈Lf ε⌉₊ - 1),
        (2 * (ℓ : ℝ) + 1) * (1 + kap * (Real.log (Lf ε) - Real.log ℓ)) := by
      refine sum_congr rfl fun ℓ hℓ => ?_
      have hℓ1 : 1 ≤ ℓ := (mem_Icc.mp hℓ).1
      have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
      have hlt : (ℓ : ℝ) < Lf ε := Nat.lt_ceil.mp (by have := (mem_Icc.mp hℓ).2; omega)
      have h1 : 1 < Lf ε / ℓ := (one_lt_div hl).mpr hlt
      have h2 : 1 < σ ℓ / ε := by
        rw [hratio ε hε ℓ hℓ1]; exact Real.one_lt_rpow h1 (by norm_num)
      have h3 : ε < σ ℓ := (one_lt_div hε).mp h2
      unfold degTerm
      rw [ite_eq_left h3, mul_div_assoc, logb_two_mul (by linarith), hratio ε hε ℓ hℓ1,
        Real.logb_rpow_eq_mul_logb_of_pos (by linarith), Real.logb,
        Real.log_div (by linarith) hl.ne']
      unfold kap
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      field_simp
    rw [hsum, sum_boundary]
    exact boundary_bounds hL1 _ hn
  -- The target `c (C/ε)^{4/3} = c L²`.
  have hT : ∀ ε : ℝ, 0 < ε → cBoundary * (C / ε) ^ ((4 : ℝ) / 3) = (1 + kap / 2) * Lf ε ^ 2 := by
    intro ε hε
    rw [cBoundary_eq, hLf]
    simp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hV hU ?_ ?_
  · filter_upwards [hev] with ε ⟨hε, h1⟩
    have hL0 : 0 < Lf ε := by linarith
    simp only [Function.comp_apply, Pi.div_apply]
    rw [hT ε hε, div_div, mul_comm (Lf ε ^ 2)]
    exact div_le_div_of_nonneg_right (hS ε hε h1).1 (by positivity)
  · filter_upwards [hev] with ε ⟨hε, h1⟩
    have hL0 : 0 < Lf ε := by linarith
    simp only [Function.comp_apply, Pi.div_apply]
    rw [hT ε hε, div_div, mul_comm (Lf ε ^ 2)]
    exact div_le_div_of_nonneg_right (hS ε hε h1).2 (by positivity)

/-! ### `prop:CoveringNumberTM` -/

/-- `ℓ^{1/2} r^ℓ → 0` for `0 < r < 1`: `lem:ExpBeatsPower` with `M = ℓ²`, `γ = 1/4`, `c = 1`. -/
theorem tendsto_sqrt_mul_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ ((1 : ℝ) / 2) * r ^ ℓ) atTop (𝓝 0) := by
  have hM : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine ((expBeatsPower hr0 hr1 one_pos (1 / 4)).comp hM).congr fun ℓ => ?_
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq hl, one_mul, Real.rpow_natCast, ← Real.rpow_natCast (ℓ : ℝ) 2,
    ← Real.rpow_mul hl]
  norm_num

/-- The constant `C_q = C^TM max_{ℓ ≥ 1} ℓ^{1/2} (ρ/q)^ℓ` of `prop:CoveringNumberTM` (the
supremum over `ℓ ∈ ℕ₀` is the same, since the term for `ℓ = 0` is `0`). -/
noncomputable def cq (Z k a R q : ℝ) : ℝ :=
  cTM Z k a R * ⨆ ℓ : ℕ, (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (a / R / q) ^ ℓ

/-- `C_q > 0` and `σ^TM_ℓ ≤ C_q q^ℓ` for all `ℓ ≥ 1`. -/
theorem cq_bound {Z k a R q : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) (hR : a < R)
    (hq : a / R < q) (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTM Z k a R * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (a / R) ^ ℓ) :
    0 < cq Z k a R q ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ ≤ cq Z k a R q * q ^ ℓ := by
  have hR0 : 0 < R := ha.trans hR
  have hρ0 : 0 < a / R := div_pos ha hR0
  have hq0 : 0 < q := hρ0.trans hq
  have hr0 : 0 < a / R / q := div_pos hρ0 hq0
  have hr1 : a / R / q < 1 := (div_lt_one hq0).mpr hq
  have hbdd := (tendsto_sqrt_mul_pow hr0 hr1).bddAbove_range
  have hC := cTM_pos hZ hk ha hR0
  refine ⟨?_, fun ℓ hℓ => ?_⟩
  · refine mul_pos hC (lt_of_lt_of_le ?_ (le_ciSup hbdd 1))
    simp only [Nat.cast_one, Real.one_rpow, pow_one, one_mul]
    exact hr0
  · rw [hσ ℓ hℓ, cq, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have e : (a / R) ^ ℓ = (a / R / q) ^ ℓ * q ^ ℓ := by
      rw [← mul_pow, div_mul_cancel₀ _ hq0.ne']
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_ciSup hbdd ℓ) (pow_pos hq0 ℓ).le

/-- **Case 1 of Proposition (Covering Number of the TM Near Fields)**,
`prop:CoveringNumberTM`, first line of `eq:CoveringNumberTM`: for `R > a`,
`σ^TM_ℓ = C^TM ℓ^{1/2} ρ^ℓ` and `q ∈ (a/R, 1)`, the volume estimate is finite and, to leading
order, `log N(ε) ≲ (1/3) log³(C_q/ε) / log²(1/q)`: for every `δ > 0`, eventually as `ε → 0`,
`log N(ε) ≤ (1 + δ) (1/3) log³(C_q/ε) / log²(1/q)`. -/
theorem coveringNumberTM_out {Z k a R : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) (hR : a < R)
    (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTM Z k a R * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (a / R) ^ ℓ)
    (q : ℝ) (hq : a / R < q) (hq1 : q < 1) :
    0 < cq Z k a R q ∧ (∀ ε : ℝ, 0 < ε → volumeLogEstimate (nfSemiAxes σ) ε ≠ ⊤) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0, (volumeLogEstimate (nfSemiAxes σ) ε).toReal ≤
        (1 + δ) * (1 / 3 * Real.logb 2 (cq Z k a R q / ε) ^ 3 / Real.logb 2 (1 / q) ^ 2) := by
  obtain ⟨hC, hle⟩ := cq_bound hZ hk ha hR hq σ hσ
  set C := cq Z k a R q
  have hq0 : 0 < q := (div_pos ha (ha.trans hR)).trans hq
  set lam := Real.logb 2 (1 / q) with hlam_def
  have hlam : 0 < lam := lam_pos hq0 hq1
  have htail := fun ε (hε : 0 < ε) => geom_tail hC hq0 hq1 hε hle
  refine ⟨hC, fun ε hε => (toReal_volumeLogEstimate σ hε _ (htail ε hε)).1, fun δ hδ => ?_⟩
  set Lf := fun ε : ℝ => Real.logb 2 (C / ε) / lam with hLf
  have hLt : Tendsto Lf (𝓝[>] 0) atTop := tendsto_threshold hC hlam
  have hU := (tendsto_upperGeom hlam).comp hLt
  filter_upwards [self_mem_nhdsWithin, hLt.eventually (eventually_ge_atTop 1),
    hU.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))] with ε hε h1 h2
  have hT : 1 / 3 * Real.logb 2 (C / ε) ^ 3 / lam ^ 2 = lam * Lf ε ^ 3 / 3 := by
    rw [hLf]; field_simp
  have hTpos : 0 < lam * Lf ε ^ 3 / 3 := by
    have : 0 < Lf ε := by linarith
    positivity
  simp only [Function.comp_apply] at h2
  rw [hT, (toReal_volumeLogEstimate σ hε _ (htail ε hε)).2]
  have h3 := (div_lt_iff₀ hTpos).mp h2
  exact (geom_upper hC hq0 hq1 hε hle h1).trans h3.le

/-- **Case 2 of Proposition (Covering Number of the TM Near Fields)**,
`prop:CoveringNumberTM`, second line of `eq:CoveringNumberTM`: for `R = a` and
`σ^TM_ℓ = C^TM ℓ^{1/2}`, the volume estimate is infinite for every `ε > 0`. -/
theorem coveringNumberTM_boundary {Z k a : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a)
    (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTM Z k a a * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (a / a) ^ ℓ)
    (ε : ℝ) (hε : 0 < ε) :
    volumeLogEstimate (nfSemiAxes σ) ε = ⊤ := by
  set C := cTM Z k a a
  have hC : 0 < C := cTM_pos hZ hk ha ha
  rw [volumeLogEstimate_eq_tsum σ ε]
  set f := fun ℓ : ℕ => if 1 ≤ ℓ then ENNReal.ofReal (degTerm σ ε ℓ) else 0 with hf
  set N := ⌊(ε / C) ^ 2⌋₊ + 1 with hN
  -- Every degree `ℓ > (ε/C)²` has semi axes larger than `ε` and contributes at least `1`.
  have hge : ∀ ℓ : ℕ, (1 : ℝ≥0∞) ≤ f (ℓ + N) := by
    intro ℓ
    have hm1 : 1 ≤ ℓ + N := by omega
    have hlt : (ε / C) ^ 2 < ((ℓ + N : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((ε / C) ^ 2)
      have hNr : (N : ℝ) = ⌊(ε / C) ^ 2⌋₊ + 1 := by rw [hN]; push_cast; ring
      have h0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      push_cast
      linarith
    have hsq : ε / C < ((ℓ + N : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      have := Real.rpow_lt_rpow (by positivity) hlt (by norm_num : (0 : ℝ) < 1 / 2)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2) = 1
        by norm_num, Real.rpow_one] at this
    have hσlt : ε < σ (ℓ + N) := by
      rw [hσ _ hm1, div_self ha.ne', one_pow, mul_one]
      rwa [div_lt_iff₀' hC] at hsq
    simp only [hf, ite_eq_left hm1, degTerm, ite_eq_left hσlt]
    rw [ENNReal.one_le_ofReal]
    have := logb_two_mul_div_pos hε hσlt
    have : (1 : ℝ) ≤ 2 * ((ℓ + N : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg (ℓ + N) : (0 : ℝ) ≤ _)]
    nlinarith
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' ℓ : ℕ, f (ℓ + N) := tsum_le_tsum hge
    _ ≤ ∑' ℓ : ℕ, f ℓ := tsum_comp_le_tsum_of_injective (add_left_injective N) f

/-! ### The two propositions -/

/-- **Proposition (Covering Number of the TE Near Fields)**, `prop:CoveringNumber`
(`eq:CoveringNumber`).  Let `R ≥ a`, `ρ = a/R` and `σ^TE_ℓ = C^TE ℓ^{-3/2} ρ^ℓ` for every
`ℓ ∈ ℕ`.  Then the volume estimate `log N(ε)` of the set of TE near fields on `S_R` is finite for
every `ε > 0`, and as `ε → 0`
* for `R > a`: `log N(ε) ∼ (1/3) log³(C^TE/ε) / log²(R/a)`;
* for `R = a`: `log N(ε) ∼ c (C^TE/ε)^{4/3}` with the constant
  `c = log 2 + 3 ∫₀¹ s log(1/s) ds > 0` of the derivation. -/
theorem coveringNumber {Z k a R : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) (hR : a ≤ R)
    (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTE Z k a * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * (a / R) ^ ℓ) :
    (∀ ε : ℝ, 0 < ε → volumeLogEstimate (nfSemiAxes σ) ε ≠ ⊤) ∧
      (a < R → (fun ε => (volumeLogEstimate (nfSemiAxes σ) ε).toReal) ~[𝓝[>] 0]
        fun ε => 1 / 3 * Real.logb 2 (cTE Z k a / ε) ^ 3 / Real.logb 2 (R / a) ^ 2) ∧
      (R = a → 0 < cBoundary ∧
        (fun ε => (volumeLogEstimate (nfSemiAxes σ) ε).toReal) ~[𝓝[>] 0]
          fun ε => cBoundary * (cTE Z k a / ε) ^ ((4 : ℝ) / 3)) := by
  rcases hR.lt_or_eq with h | h
  · obtain ⟨hfin, hequiv⟩ := coveringNumberTE_out hZ hk ha h σ hσ
    exact ⟨hfin, fun _ => hequiv, fun h' => absurd h' (ne_of_gt h)⟩
  · subst h
    obtain ⟨hfin, hequiv⟩ := coveringNumberTE_boundary hZ hk ha σ hσ
    exact ⟨hfin, fun h' => absurd h' (lt_irrefl _), fun _ => ⟨cBoundary_pos, hequiv⟩⟩

/-- **Proposition (Covering Number of the TM Near Fields)**, `prop:CoveringNumberTM`
(`eq:CoveringNumberTM`).  Let `R ≥ a`, `ρ = a/R` and `σ^TM_ℓ = C^TM ℓ^{1/2} ρ^ℓ` for every
`ℓ ∈ ℕ`.  Then, for the volume estimate `log N(ε)` of the set of TM near fields on `S_R`,
* for `R > a` and `q ∈ (a/R, 1)`: with the constant `C_q > 0`, `log N(ε)` is finite for every
  `ε > 0` and `log N(ε) ≲ (1/3) log³(C_q/ε) / log²(1/q)` to leading order as `ε → 0`, that is,
  for every `δ > 0` eventually `log N(ε) ≤ (1 + δ) (1/3) log³(C_q/ε) / log²(1/q)`;
* for `R = a`: `log N(ε) = ∞` for every `ε > 0`. -/
theorem coveringNumberTM {Z k a R : ℝ} (hZ : 0 < Z) (hk : 0 < k) (ha : 0 < a) (hR : a ≤ R)
    (σ : ℕ → ℝ)
    (hσ : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ = cTM Z k a R * (ℓ : ℝ) ^ ((1 : ℝ) / 2) * (a / R) ^ ℓ) :
    (a < R → ∀ q : ℝ, a / R < q → q < 1 →
      0 < cq Z k a R q ∧ (∀ ε : ℝ, 0 < ε → volumeLogEstimate (nfSemiAxes σ) ε ≠ ⊤) ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0, (volumeLogEstimate (nfSemiAxes σ) ε).toReal ≤
          (1 + δ) * (1 / 3 * Real.logb 2 (cq Z k a R q / ε) ^ 3 / Real.logb 2 (1 / q) ^ 2)) ∧
      (R = a → ∀ ε : ℝ, 0 < ε → volumeLogEstimate (nfSemiAxes σ) ε = ⊤) := by
  refine ⟨fun h q hq hq1 => coveringNumberTM_out hZ hk ha h σ hσ q hq hq1, fun h => ?_⟩
  subst h
  exact coveringNumberTM_boundary hZ hk ha σ hσ

end NFCovering

end Thesis
