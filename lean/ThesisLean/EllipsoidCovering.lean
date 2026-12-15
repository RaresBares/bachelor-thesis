/-
Lemmas and corollary of proofs/08_EllipsoidEntropy.tex on the covering number of an
ellipsoid (`def:Ellipsoid`, `def:CoveringNumber`).

Lemma (Lower Bound on the Covering Number of an Ellipsoid), label `lem:EllipsoidLower`.
Let `E` be an ellipsoid with semi axes `σ_n`, `n ∈ ℕ`, and counting function `n(·)`, and let
`0 < ε < σ_1`.  Then
  `N(ε; E) ≥ ∏_{n=1}^{n(ε)} σ_n/ε = ∏_{n : σ_n > ε} σ_n/ε`,
and hence
  `log N(ε; E) ≥ ∑_{n : σ_n > ε} log(σ_n/ε)`             (`eq:EllipsoidEntropyLower`).

Lemma (Upper Bound on the Covering Number of an Ellipsoid), label `lem:EllipsoidUpper`.
Let `E` be an ellipsoid with semi axes `σ_n`, `n ∈ ℕ`, and counting function `n(·)`, and let
`0 < ε < σ_1`.  Then
  `log N(ε; E) ≤ n(ε/4) log(4 √n(ε/4) σ_1/ε + 1)`         (`eq:EllipsoidEntropyUpper`).

Corollary (Metric Entropy of an Ellipsoid), label `cor:EllipsoidEntropy`.
Let `E` be an ellipsoid with semi axes `σ_n`, `n ∈ ℕ`, and counting function `n(·)`.  Then `E`
is compact, and for every `0 < ε < σ_1`,
  `∑_{n : σ_n > ε} log(σ_n/ε) ≤ log N(ε; E) ≤ n(ε/4) log(4 √n(ε/4) σ_1/ε + 1)`
                                                            (`eq:EllipsoidEntropy`).

The logarithm is to base `2`.  `H` is a real inner product space; it is assumed complete
(a Hilbert space) only for the compactness in the corollary, the two lemmas hold without
completeness.  The ellipsoid `eq:ellipsoid`, the conditions `eq:SemiAxes` on the semi axes
(`IsSemiAxes`) and the counting function `eq:counting_function` (`countingFn`) are the
definitions of `ThesisLean/DecayAndFFExponent.lean`, the covering number `N(ε; E)`
(`def:CoveringNumber`, with values in `ℕ∞`) is that of `ThesisLean/CodeLengthCovering.lean`.
The index `n ∈ ℕ = {1, 2, …}` of the thesis is `n - 1` in Lean, so `σ_1` is `σ 0`, and the
semi axes larger than `δ > 0` are `σ 0, …, σ (n(δ) - 1)` (`setOf_lt_eq_range`, last sentence of
`rem:EllipsoidWellDefined`); the products and sums over `{n : σ_n > ε}` are therefore written
over `Finset.range (countingFn σ ε)`.

The lower bound is stated for a finite covering number `N(ε; E) = K`; if `N(ε; E) = ∞`, the
thesis notes that it holds trivially (and by the upper bound this case does not occur).
The upper bound includes the finiteness of `N(ε; E)`.

Assumptions: none.  The proofs use no result of the literature beyond Mathlib (Bessel's
inequality, the volume of balls and of linear images in `ℝ^N`, the characterization of compact
sets as closed totally bounded subsets of a complete space) and no unformalized thesis result.
All steps of the thesis proofs (projection, covering in `ℝ^N`, volume comparison; truncation,
grid, rounding, centers in the ellipsoid, counting; finite coverings, closedness) are proved.
-/
import ThesisLean.DecayAndFFExponent

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Thesis

namespace EllipsoidCovering

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Series along an orthonormal sequence -/

/-- Coefficients of a series along an orthonormal sequence (`eq:EllipsoidCoefficient`):
if `x = ∑ β_n e_n`, then `⟪e_m, x⟫ = β_m`. -/
theorem inner_eq_of_hasSum {e : ℕ → H} (he : Orthonormal ℝ e) {β : ℕ → ℝ} {x : H}
    (hx : HasSum (fun n => β n • e n) x) (m : ℕ) : inner ℝ (e m) x = β m := by
  have h := (innerSL ℝ (e m)).hasSum hx
  have hterm : ∀ n, innerSL ℝ (e m) (β n • e n) = if n = m then β m else 0 := fun n => by
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp he]
    by_cases hn : n = m
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  simp only [hterm] at h
  rw [← innerSL_apply_apply]
  exact h.unique (hasSum_ite_eq m (β m))

/-- A series along an orthonormal sequence is orthogonal to every element that is orthogonal
to all `e_n`. -/
theorem inner_eq_zero_of_hasSum {e : ℕ → H} {β : ℕ → ℝ} {x y : H}
    (hx : HasSum (fun n => β n • e n) x) (hy : ∀ n, inner ℝ y (e n) = 0) :
    inner ℝ y x = 0 := by
  have h := (innerSL ℝ y).hasSum hx
  simp only [innerSL_apply_apply, inner_smul_right, hy, mul_zero] at h
  exact h.unique hasSum_zero

/-- The squared norm of a finite sum along an orthonormal sequence. -/
theorem norm_sq_sum {e : ℕ → H} (he : Orthonormal ℝ e) (β : ℕ → ℝ) (s : Finset ℕ) :
    ‖∑ n ∈ s, β n • e n‖ ^ 2 = ∑ n ∈ s, β n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [inner_smul_left, he.inner_right_sum β hn]
  simp [sq]

/-- The squared norm of a series `x = ∑ β_n e_n` along an orthonormal sequence is at most
every bound of the partial sums of `∑ β_n²`. -/
theorem norm_sq_le_of_hasSum {e : ℕ → H} (he : Orthonormal ℝ e) {β : ℕ → ℝ} {x : H}
    (hx : HasSum (fun n => β n • e n) x) {B : ℝ}
    (hB : ∀ M, ∑ n ∈ Finset.range M, β n ^ 2 ≤ B) : ‖x‖ ^ 2 ≤ B := by
  have h : Tendsto (fun M => ‖∑ n ∈ Finset.range M, β n • e n‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) :=
    hx.tendsto_sum_nat.norm.pow 2
  refine le_of_tendsto' h fun M => ?_
  rw [norm_sq_sum he]
  exact hB M

omit [InnerProductSpace ℝ H] in
/-- From squared norms to norms. -/
theorem norm_le_of_sq_le {x : H} {r : ℝ} (hr : 0 ≤ r) (h : ‖x‖ ^ 2 ≤ r ^ 2) : ‖x‖ ≤ r :=
  (sq_le_sq₀ (norm_nonneg x) hr).mp h

/-! ### The semi axes larger than `δ` (`rem:EllipsoidWellDefined`) -/

/-- The semi axes larger than `δ > 0` are `σ_1, …, σ_{n(δ)}` (in Lean `σ 0, …, σ (n(δ) - 1)`),
last sentence of `rem:EllipsoidWellDefined`. -/
theorem setOf_lt_eq_range {σ : ℕ → ℝ} (hσ : IsSemiAxes σ) {δ : ℝ} (hδ : 0 < δ) :
    {n | δ < σ n} = ↑(Finset.range (countingFn σ δ)) := by
  classical
  have hex : ∃ n, ¬ δ < σ n := by
    obtain ⟨n, hn⟩ := (hσ.2.2.eventually (gt_mem_nhds hδ)).exists
    exact ⟨n, not_lt.mpr hn.le⟩
  have hS : {n | δ < σ n} = ↑(Finset.range (Nat.find hex)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      by_contra hc
      exact Nat.find_spec hex (lt_of_lt_of_le h (hσ.1 (not_lt.mp hc)))
    · intro h
      exact not_not.mp (Nat.find_min hex h)
  have hn : countingFn σ δ = Nat.find hex := by
    rw [countingFn, hS, Set.ncard_coe_finset, Finset.card_range]
  rw [hn, hS]

theorem lt_countingFn_iff {σ : ℕ → ℝ} (hσ : IsSemiAxes σ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    n < countingFn σ δ ↔ δ < σ n := by
  have h := Set.ext_iff.mp (setOf_lt_eq_range hσ hδ) n
  simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at h
  exact h.symm

/-- The coefficients of an element of the ellipsoid satisfy `α_n² ≤ σ_n²`. -/
theorem sq_le_of_mem {σ : ℕ → ℝ} (hσ : IsSemiAxes σ) {α : ℕ → ℝ}
    (hs : Summable fun n => α n ^ 2 / σ n ^ 2) (hle : ∑' n, α n ^ 2 / σ n ^ 2 ≤ 1) (n : ℕ) :
    α n ^ 2 ≤ σ n ^ 2 := by
  have hσn : 0 < σ n ^ 2 := by have := hσ.2.1 n; positivity
  have h1 : α n ^ 2 / σ n ^ 2 ≤ 1 := by
    have := hs.sum_le_tsum {n} (fun i _ => by positivity)
    rw [Finset.sum_singleton] at this
    exact this.trans hle
  rwa [div_le_one hσn] at h1

/-! ### Lemma `lem:EllipsoidLower` -/

/-- **Lemma (Lower Bound on the Covering Number of an Ellipsoid)**, `lem:EllipsoidLower`
(`eq:EllipsoidEntropyLower`): for `0 < ε < σ_1` and a finite covering number
`N(ε; E) = K`,
  `∏_{n : σ_n > ε} σ_n/ε ≤ K`  and  `∑_{n : σ_n > ε} log₂(σ_n/ε) ≤ log₂ K`,
where `{n : σ_n > ε} = {0, …, n(ε) - 1}` in Lean (`setOf_lt_eq_range`).

The proof is that of the thesis: the projection `π_N(f) = (⟪f, e_1⟫, …, ⟪f, e_N⟫)`,
`N = n(ε)`, does not increase distances (Bessel's inequality), so the `K` balls of radius `ε`
around the projected centers cover `E_N = D_N(B_N)`, and comparing volumes in `ℝ^N` gives
`σ_1 ⋯ σ_N vol(B_N) ≤ K ε^N vol(B_N)`. -/
theorem ellipsoidLower {e : ℕ → H} (he : Orthonormal ℝ e) {σ : ℕ → ℝ} (hσ : IsSemiAxes σ)
    {ε : ℝ} (hε : 0 < ε) (_hεσ : ε < σ 0) {K : ℕ}
    (hK : coveringNumber ε (ellipsoid e σ) = K) :
    ∏ n ∈ Finset.range (countingFn σ ε), σ n / ε ≤ K ∧
      ∑ n ∈ Finset.range (countingFn σ ε), Real.logb 2 (σ n / ε) ≤ Real.logb 2 K := by
  classical
  set N := countingFn σ ε with hNdef
  obtain ⟨s, ⟨-, hcov⟩, hcard⟩ := exists_covering_of_coveringNumber_eq hK
  -- Step "Projection": `π_N : H → ℝ^N`.
  let π : H → EuclideanSpace ℝ (Fin N) := fun f => WithLp.toLp 2 (fun i => inner ℝ (e i) f)
  -- The stretching map `D_N(x) = (σ_1 x_1, …, σ_N x_N)` and its determinant.
  let L := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  let D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (L.symm : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∘ₗ
      Matrix.toLin' (Matrix.diagonal fun i : Fin N => σ i) ∘ₗ
      (L.symm.symm : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (Fin N → ℝ))
  have hdet : LinearMap.det D = ∏ n ∈ Finset.range N, σ n := by
    simp only [D]
    rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_diagonal,
      Fin.prod_univ_eq_prod_range (fun n => σ n) N]
  have hD : ∀ x i, D x i = σ i * x i := fun x i => by
    simp [D, L, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hprod : 0 < ∏ n ∈ Finset.range N, σ n :=
    Finset.prod_pos fun n _ => hσ.2.1 n
  -- Step "Covering in `ℝ^N`": the balls around the projected centers cover `E_N = D_N(B_N)`.
  have hsub : D '' Metric.closedBall 0 1 ⊆ ⋃ c ∈ s, Metric.closedBall (π c) ε := by
    rintro _ ⟨x, hx, rfl⟩
    -- The element `f = ∑_{n ≤ N} (D_N x)_n e_n` of `E` with `π_N(f) = D_N(x)`.
    let a : ℕ → ℝ := fun n => if hn : n < N then σ n * x ⟨n, hn⟩ else 0
    have ha0 : ∀ n ∉ Finset.range N, a n = 0 := fun n hn => by
      simp [a, Finset.mem_range.not.mp hn]
    set f := ∑ n ∈ Finset.range N, a n • e n with hfdef
    have hfs : HasSum (fun n => a n • e n) f :=
      hasSum_sum_of_ne_finset_zero fun n hn => by rw [ha0 n hn, zero_smul]
    have hz : ∀ n ∉ Finset.range N, a n ^ 2 / σ n ^ 2 = 0 := fun n hn => by
      rw [ha0 n hn]; simp
    have hfE : f ∈ ellipsoid e σ := by
      refine ⟨a, hfs, summable_of_ne_finset_zero hz, ?_⟩
      rw [tsum_eq_sum hz, Finset.sum_range (fun n => a n ^ 2 / σ n ^ 2)]
      have hterm : ∀ i : Fin N, a i ^ 2 / σ i ^ 2 = x i ^ 2 := fun i => by
        have hσi : σ i ≠ 0 := (hσ.2.1 i).ne'
        simp only [a, dite_eq_left_of_eq_true (eq_true i.2), Fin.eta]
        field_simp
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← EuclideanSpace.real_norm_sq_eq]
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      nlinarith [norm_nonneg x]
    obtain ⟨c, hc, hfc⟩ := hcov f hfE
    have hπf : π f = D x := by
      ext i
      rw [hD]
      simp only [π]
      rw [inner_eq_of_hasSum he hfs]
      simp [a]
    refine Set.mem_iUnion₂.mpr ⟨c, hc, ?_⟩
    rw [Metric.mem_closedBall, ← hπf, dist_eq_norm]
    -- `π_N` does not increase distances (`eq:ProjectionContraction`, Bessel's inequality).
    have h1 : ‖π f - π c‖ ^ 2 ≤ ‖f - c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin N, ((π f - π c) i) ^ 2
          = ∑ n ∈ Finset.range N, ‖inner ℝ (e n) (f - c)‖ ^ 2 := by
            rw [← Fin.sum_univ_eq_sum_range (fun n => ‖inner ℝ (e n) (f - c)‖ ^ 2) N]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [π, inner_sub_right, Real.norm_eq_abs, sq_abs]
        _ ≤ ‖f - c‖ ^ 2 := he.sum_inner_products_le (f - c)
    exact norm_le_of_sq_le hε.le (h1.trans (pow_le_pow_left₀ (norm_nonneg _) hfc 2))
  -- Step "Volume Comparison".
  set V := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) with hVdef
  have hV0 : V ≠ 0 := (Metric.measure_closedBall_pos _ _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have hvol : ENNReal.ofReal (∏ n ∈ Finset.range N, σ n) * V ≤
      ENNReal.ofReal ((s.card : ℝ) * ε ^ N) * V := by
    calc ENNReal.ofReal (∏ n ∈ Finset.range N, σ n) * V
        = volume (D '' Metric.closedBall 0 1) := by
          rw [Measure.addHaar_image_linearMap, hdet, abs_of_pos hprod]
      _ ≤ volume (⋃ c ∈ s, Metric.closedBall (π c) ε) := measure_mono hsub
      _ ≤ ∑ c ∈ s, volume (Metric.closedBall (π c) ε) := measure_biUnion_finset_le s _
      _ = ∑ _c ∈ s, ENNReal.ofReal (ε ^ N) * V := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Measure.addHaar_closedBall' _ _ hε.le, finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal ((s.card : ℝ) * ε ^ N) * V := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [ENNReal.mul_le_mul_iff_left hV0 hVt,
    ENNReal.ofReal_le_ofReal_iff (by positivity), hcard] at hvol
  -- Dividing by `ε^N` gives the product bound.
  have hprodle : ∏ n ∈ Finset.range N, σ n / ε ≤ K := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      div_le_iff₀ (pow_pos hε N)]
    exact hvol
  refine ⟨hprodle, ?_⟩
  -- Taking the logarithm.
  have hpos : ∀ n ∈ Finset.range N, σ n / ε ≠ 0 := fun n _ =>
    (div_pos (hσ.2.1 n) hε).ne'
  rw [← Real.logb_prod _ _ hpos]
  exact Real.logb_le_logb_of_le one_lt_two
    (Finset.prod_pos fun n _ => div_pos (hσ.2.1 n) hε) hprodle

/-! ### Lemma `lem:EllipsoidUpper` -/

/-- The midpoints `τ_j = -s + (2j-1) s/T`, `j ∈ {1, …, T}` (in Lean `j = k + 1`,
`k ∈ {0, …, T-1}`), of the `T` intervals of equal length `2s/T` that divide `[-s, s]`: every
number in `[-s, s]` has distance at most `s/T` to one of them (step "Grid"). -/
theorem exists_midpoint {s : ℝ} (hs : 0 < s) {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα : |α| ≤ s) :
    ∃ k : Fin T, |α - (-s + (2 * (k : ℝ) + 1) * s / T)| ≤ s / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  set u := (α + s) * T / (2 * s) with hudef
  have hu0 : 0 ≤ u := by rw [hudef]; apply div_nonneg <;> nlinarith
  have huT : u ≤ T := by
    rw [hudef, div_le_iff₀ (by positivity)]
    nlinarith
  set k := min (T - 1) ⌊u⌋₊ with hkdef
  have hk : (k : ℝ) ≤ u ∧ u ≤ k + 1 := by
    rcases le_total ⌊u⌋₊ (T - 1) with h | h
    · rw [hkdef, min_eq_right h]
      exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
    · rw [hkdef, min_eq_left h, Nat.cast_sub hT, Nat.cast_one]
      have h1 : ((T - 1 : ℕ) : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h
      rw [Nat.cast_sub hT, Nat.cast_one] at h1
      exact ⟨h1.trans (Nat.floor_le hu0), by linarith⟩
  refine ⟨⟨k, by omega⟩, ?_⟩
  have hα' : α = -s + 2 * s * u / T := by
    rw [hudef]; field_simp; ring
  have hdiff : α - (-s + (2 * (k : ℝ) + 1) * s / T) = s / T * (2 * u - 2 * k - 1) := by
    rw [hα']; field_simp; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < s / T)]
  refine mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith [hk.1, hk.2]

/-- **Lemma (Upper Bound on the Covering Number of an Ellipsoid)**, `lem:EllipsoidUpper`
(`eq:EllipsoidEntropyUpper`): for `0 < ε < σ_1`, the covering number `N(ε; E) = K` is finite
and
  `log₂ K ≤ n(ε/4) log₂(4 √n(ε/4) σ_1/ε + 1)`.

The proof is that of the thesis: with `N = n(ε/4)`, the truncation `f_N` of `f ∈ E` satisfies
`‖f - f_N‖ ≤ ε/4` (`eq:EllipsoidTruncation`); rounding the `N` coefficients of `f_N` to the
midpoints of `T = ⌈2σ_1/h⌉` intervals of length at most `h = ε/(2√N)` gives a grid point `g`
with `‖f - g‖ ≤ ε/2` (`eq:EllipsoidRounding`); replacing each grid point by an element `c_g`
of `E` at distance at most `ε/2` gives an `ε`-covering with at most `T^N` elements, and
`T < 2σ_1/h + 1 = 4√N σ_1/ε + 1`. -/
theorem ellipsoidUpper {e : ℕ → H} (he : Orthonormal ℝ e) {σ : ℕ → ℝ} (hσ : IsSemiAxes σ)
    {ε : ℝ} (hε : 0 < ε) (hεσ : ε < σ 0) :
    ∃ K : ℕ, coveringNumber ε (ellipsoid e σ) = K ∧
      Real.logb 2 K ≤ (countingFn σ (ε / 4) : ℝ) *
        Real.logb 2 (4 * √(countingFn σ (ε / 4) : ℝ) * σ 0 / ε + 1) := by
  classical
  have hε4 : 0 < ε / 4 := by positivity
  set N := countingFn σ (ε / 4) with hNdef
  have hN : ∀ n, n < N ↔ ε / 4 < σ n := lt_countingFn_iff hσ hε4
  -- `N ≥ 1`, since `σ_1 > ε/4`.
  have hN1 : 1 ≤ N := (hN 0).mpr (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsqN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
  set s0 := σ 0 with hs0
  have hs0pos : 0 < s0 := hσ.2.1 0
  -- Step "Grid": the step size `h` (`eq:EllipsoidStepSize`) and the number `T` of intervals.
  set h := ε / (2 * √(N : ℝ)) with hhdef
  have hhpos : 0 < h := by positivity
  set T := ⌈2 * s0 / h⌉₊ with hTdef
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by
    rw [hTdef]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hTge : 2 * s0 / h ≤ T := Nat.le_ceil _
  -- Half the interval length is at most `h/2`.
  have hhalf : s0 / T ≤ h / 2 := by
    rw [div_le_iff₀ hTpos]
    rw [div_le_iff₀ hhpos] at hTge
    nlinarith
  -- `√N h/2 = ε/4`.
  have hNh : (N : ℝ) * (h / 2) ^ 2 = (ε / 4) ^ 2 := by
    rw [hhdef, div_pow, div_pow, mul_pow, Real.sq_sqrt hNpos.le]
    field_simp
    ring
  -- The midpoints and the grid points.
  let mid : Fin T → ℝ := fun k => -s0 + (2 * (k : ℝ) + 1) * s0 / T
  let tc : (Fin N → Fin T) → ℕ → ℝ := fun t n => if hn : n < N then mid (t ⟨n, hn⟩) else 0
  let g : (Fin N → Fin T) → H := fun t => ∑ n ∈ Finset.range N, tc t n • e n
  -- Step "Rounding": every element of `E` has distance at most `ε/2` to a grid point.
  have hround : ∀ f ∈ ellipsoid e σ, ∃ t, ‖f - g t‖ ≤ ε / 2 := by
    rintro f ⟨α, hαf, hαs, hαle⟩
    -- All coefficients lie in `[-σ_1, σ_1]`.
    have hαb : ∀ n, |α n| ≤ s0 := fun n => by
      have h1 := sq_le_of_mem hσ hαs hαle n
      have h2 : |α n| ≤ σ n := by
        rw [← abs_of_pos (hσ.2.1 n)]; exact sq_le_sq.mp h1
      exact h2.trans (hσ.1 (Nat.zero_le n))
    choose kf hkf using fun i : Fin N => exists_midpoint hs0pos hT1 (hαb i)
    refine ⟨kf, ?_⟩
    set fN := ∑ n ∈ Finset.range N, α n • e n with hfN
    -- Step "Truncation" (`eq:EllipsoidTruncation`): `‖f - f_N‖ ≤ ε/4`.
    have htrunc : ‖f - fN‖ ≤ ε / 4 := by
      have hs : HasSum (fun n => (α n - if n ∈ Finset.range N then α n else 0) • e n)
          (f - fN) := by
        have h2 : HasSum (fun n => (if n ∈ Finset.range N then α n else 0) • e n) fN := by
          have : HasSum (fun n => (if n ∈ Finset.range N then α n else 0) • e n)
              (∑ n ∈ Finset.range N, (if n ∈ Finset.range N then α n else 0) • e n) :=
            hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
          convert this using 1
          refine Finset.sum_congr rfl fun n hn => ?_
          simp [hn]
        convert hαf.sub h2 using 1
        funext n
        rw [sub_smul]
      refine norm_le_of_sq_le hε4.le (norm_sq_le_of_hasSum he hs fun M => ?_)
      have hterm : ∀ n, (α n - if n ∈ Finset.range N then α n else 0) ^ 2 ≤
          (ε / 4) ^ 2 * (α n ^ 2 / σ n ^ 2) := fun n => by
        by_cases hn : n ∈ Finset.range N
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hn), sub_self]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]; positivity
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hn), sub_zero]
          have hσn : 0 < σ n := hσ.2.1 n
          have hle : σ n ≤ ε / 4 := not_lt.mp fun h => hn (Finset.mem_range.mpr ((hN n).mpr h))
          have hsq : σ n ^ 2 ≤ (ε / 4) ^ 2 := pow_le_pow_left₀ hσn.le hle 2
          calc α n ^ 2 = σ n ^ 2 * (α n ^ 2 / σ n ^ 2) := by field_simp
            _ ≤ (ε / 4) ^ 2 * (α n ^ 2 / σ n ^ 2) := by gcongr
      calc ∑ n ∈ Finset.range M, (α n - if n ∈ Finset.range N then α n else 0) ^ 2
          ≤ ∑ n ∈ Finset.range M, (ε / 4) ^ 2 * (α n ^ 2 / σ n ^ 2) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = (ε / 4) ^ 2 * ∑ n ∈ Finset.range M, α n ^ 2 / σ n ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (ε / 4) ^ 2 * 1 := by
            gcongr
            exact (hαs.sum_le_tsum _ fun i _ => by positivity).trans hαle
        _ = (ε / 4) ^ 2 := mul_one _
    -- The rounding errors: `‖f_N - g‖ ≤ √N h/2 = ε/4` (`eq:EllipsoidMidpointError`).
    have hgrid : ‖fN - g kf‖ ≤ ε / 4 := by
      have hdiff : fN - g kf = ∑ n ∈ Finset.range N, (α n - tc kf n) • e n := by
        simp only [hfN, g, sub_smul, Finset.sum_sub_distrib]
      refine norm_le_of_sq_le hε4.le ?_
      rw [hdiff, norm_sq_sum he]
      calc ∑ n ∈ Finset.range N, (α n - tc kf n) ^ 2
          ≤ ∑ _n ∈ Finset.range N, (h / 2) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnN : n < N := Finset.mem_range.mp hn
            have h1 : |α n - tc kf n| ≤ h / 2 := by
              simp only [tc, dite_eq_left_of_eq_true (eq_true hnN)]
              exact (hkf ⟨n, hnN⟩).trans hhalf
            exact sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
        _ = (ε / 4) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hNh]
    calc ‖f - g kf‖ = ‖(f - fN) + (fN - g kf)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f - fN‖ + ‖fN - g kf‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add htrunc hgrid
      _ = ε / 2 := by ring
  -- Step "Centers in the Ellipsoid": replace `g` by an element `c_g ∈ E` with
  -- `‖g - c_g‖ ≤ ε/2` (`eq:EllipsoidCenterDistance`), if there is one.
  let P : (Fin N → Fin T) → Prop := fun t => ∃ c ∈ ellipsoid e σ, ‖g t - c‖ ≤ ε / 2
  let cen : (Fin N → Fin T) → H := fun t => if hP : P t then hP.choose else 0
  have hcenE : ∀ t, cen t ∈ ellipsoid e σ := fun t => by
    by_cases hP : P t
    · simp only [cen, dite_eq_left_of_eq_true (eq_true hP)]; exact hP.choose_spec.1
    · simp only [cen, dite_eq_right_of_eq_false (eq_false hP)]; exact FFExponent.zero_mem_ellipsoid e σ
  let S : Finset H := Finset.univ.image cen
  have hcov : IsCovering ε (ellipsoid e σ) S := by
    refine ⟨fun x hx => ?_, fun f hf => ?_⟩
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
      exact hcenE t
    · obtain ⟨t, ht⟩ := hround f hf
      have hP : P t := ⟨f, hf, by rw [norm_sub_rev]; exact ht⟩
      refine ⟨cen t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩
      have hc : ‖g t - cen t‖ ≤ ε / 2 := by
        simp only [cen, dite_eq_left_of_eq_true (eq_true hP)]; exact hP.choose_spec.2
      calc ‖f - cen t‖ = ‖(f - g t) + (g t - cen t)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖f - g t‖ + ‖g t - cen t‖ := norm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add ht hc
        _ = ε := by ring
  -- Step "Counting": at most `T^N` centers.
  have hScard : S.card ≤ T ^ N := by
    calc S.card ≤ (Finset.univ : Finset (Fin N → Fin T)).card := Finset.card_image_le
      _ = T ^ N := by simp
  have hle : coveringNumber ε (ellipsoid e σ) ≤ ((T ^ N : ℕ) : ℕ∞) :=
    (coveringNumber_le hcov).trans (by exact_mod_cast hScard)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, coveringNumber ε (ellipsoid e σ) = K :=
    (ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle)).imp
      fun _ h => h.symm
  refine ⟨K, hK, ?_⟩
  have hKT : K ≤ T ^ N := by rw [hK] at hle; exact_mod_cast hle
  have hK1 : 1 ≤ K :=
    CodeLengthTail.one_le_of_coveringNumber_eq ⟨0, FFExponent.zero_mem_ellipsoid e σ⟩ hK
  -- `T < 2σ_1/h + 1 = 4√N σ_1/ε + 1`.
  have hTlt : (T : ℝ) ≤ 4 * √(N : ℝ) * s0 / ε + 1 := by
    have h1 : (T : ℝ) < 2 * s0 / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 * s0 / h = 4 * √(N : ℝ) * s0 / ε := by
      rw [hhdef]; field_simp; ring
    linarith
  calc Real.logb 2 K ≤ Real.logb 2 ((T : ℝ) ^ N) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hK1) (by exact_mod_cast hKT)
    _ = N * Real.logb 2 T := Real.logb_pow _ _ _
    _ ≤ N * Real.logb 2 (4 * √(N : ℝ) * s0 / ε + 1) := by
        exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hTpos hTlt)
          (Nat.cast_nonneg _)

/-! ### Corollary `cor:EllipsoidEntropy` -/

/-- Every ellipsoid in a Hilbert space is compact (first part of `cor:EllipsoidEntropy`).

The proof is that of the thesis: `E` has a finite `ε`-covering for every `ε > 0` (step "Finite
Coverings", by `lem:EllipsoidUpper`), and `E` is closed (step "Closedness": the limit `f` of a
sequence in `E` has coefficients `α_n = ⟪f, e_n⟫` with `∑ α_n²/σ_n² ≤ 1`, and `f` equals
`g = ∑ α_n e_n`, because `f - g` is orthogonal to `g` and to every element of the sequence).
For the finite coverings, the radius `min (ε/2, σ_1/2) < σ_1` is used for every `ε > 0`, which
replaces the case distinction `ε < σ_1` / `ε ≥ σ_1` of the thesis. -/
theorem isCompact_ellipsoid [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e)
    {σ : ℕ → ℝ} (hσ : IsSemiAxes σ) : IsCompact (ellipsoid e σ) := by
  have hs0 : 0 < σ 0 := hσ.2.1 0
  refine TotallyBounded.isCompact_of_isClosed ?_ ?_
  · -- Step "Finite Coverings".
    rw [Metric.totallyBounded_iff]
    intro r hr
    set ρ := min (r / 2) (σ 0 / 2) with hρ
    have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
    have hρσ : ρ < σ 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hρr : ρ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨K, hK, -⟩ := ellipsoidUpper he hσ hρpos hρσ
    obtain ⟨S, ⟨-, hcov⟩, -⟩ := exists_covering_of_coveringNumber_eq hK
    refine ⟨S, S.finite_toSet, fun f hf => ?_⟩
    obtain ⟨c, hc, hfc⟩ := hcov f hf
    exact Set.mem_iUnion₂.mpr ⟨c, hc, by rw [Metric.mem_ball, dist_eq_norm]; linarith⟩
  · -- Step "Closedness".
    rw [← isSeqClosed_iff_isClosed]
    intro F f hF hlim
    choose β hβsum hβs hβle using hF
    set α : ℕ → ℝ := fun n => inner ℝ (e n) f with hαdef
    -- The coefficients of `F k` converge to those of `f`.
    have hcoef : ∀ n, Tendsto (fun k => β k n) atTop (𝓝 (α n)) := fun n => by
      have := ((innerSL ℝ (e n)).continuous.tendsto f).comp hlim
      simp only [Function.comp_def, innerSL_apply_apply, inner_eq_of_hasSum he (hβsum _)]
        at this
      exact this
    -- The coefficients of `f` satisfy the condition in `eq:ellipsoid`.
    have hnn : ∀ n, 0 ≤ α n ^ 2 / σ n ^ 2 := fun n => by positivity
    have hpart : ∀ M, ∑ n ∈ Finset.range M, α n ^ 2 / σ n ^ 2 ≤ 1 := fun M => by
      have hT : Tendsto (fun k => ∑ n ∈ Finset.range M, β k n ^ 2 / σ n ^ 2) atTop
          (𝓝 (∑ n ∈ Finset.range M, α n ^ 2 / σ n ^ 2)) :=
        tendsto_finsetSum _ fun n _ => ((hcoef n).pow 2).div_const _
      refine le_of_tendsto' hT fun k => ?_
      exact ((hβs k).sum_le_tsum _ fun i _ => by positivity).trans (hβle k)
    have hsumm : Summable fun n => α n ^ 2 / σ n ^ 2 := summable_of_sum_range_le hnn hpart
    have htsum : ∑' n, α n ^ 2 / σ n ^ 2 ≤ 1 := Real.tsum_le_of_sum_range_le hnn hpart
    -- The series `g = ∑ α_n e_n` converges, since `∑ α_n² ≤ σ_1² ∑ α_n²/σ_n²`.
    have hsq : Summable fun n => α n ^ 2 := by
      refine (hsumm.mul_left (σ 0 ^ 2)).of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_
      have hσn : 0 < σ n := hσ.2.1 n
      have h1 : σ n ^ 2 ≤ σ 0 ^ 2 := pow_le_pow_left₀ hσn.le (hσ.1 (Nat.zero_le n)) 2
      calc α n ^ 2 = σ n ^ 2 * (α n ^ 2 / σ n ^ 2) := by field_simp
        _ ≤ σ 0 ^ 2 * (α n ^ 2 / σ n ^ 2) := by gcongr
    have hgs : Summable fun n => α n • e n := by
      have := (he.orthogonalFamily.summable_iff_norm_sq_summable α).mpr
        (by simpa [Real.norm_eq_abs, sq_abs] using hsq)
      simpa [LinearIsometry.toSpanSingleton_apply] using this
    set g := ∑' n, α n • e n with hgdef
    have hg : HasSum (fun n => α n • e n) g := hgs.hasSum
    -- `f = g`: the difference `f - g` is orthogonal to every `e_n`.
    set d := f - g with hddef
    have hd : ∀ n, inner ℝ d (e n) = 0 := fun n => by
      rw [hddef, inner_sub_left, real_inner_comm (e n) f, real_inner_comm (e n) g,
        inner_eq_of_hasSum he hg n]
      exact sub_self _
    have hdF : ∀ k, inner ℝ d (F k) = 0 := fun k => inner_eq_zero_of_hasSum (hβsum k) hd
    have hdg : inner ℝ d g = 0 := inner_eq_zero_of_hasSum hg hd
    have hdf : inner ℝ d f = 0 := by
      have h1 : Tendsto (fun k => inner ℝ d (F k)) atTop (𝓝 (inner ℝ d f)) :=
        ((innerSL ℝ d).continuous.tendsto f).comp hlim
      simp only [hdF] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hd0 : d = 0 := by
      have h1 : ‖d‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [show d = f - g from hddef]
        rw [inner_sub_right, hdf, hdg, sub_zero]
      exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
    have hfg : f = g := sub_eq_zero.mp hd0
    exact ⟨α, hfg ▸ hg, hsumm, htsum⟩

/-- **Corollary (Metric Entropy of an Ellipsoid)**, `cor:EllipsoidEntropy`
(`eq:EllipsoidEntropy`): the ellipsoid `E` is compact, and for every `0 < ε < σ_1` the
covering number `N(ε; E) = K` is finite and
  `∑_{n : σ_n > ε} log₂(σ_n/ε) ≤ log₂ K ≤ n(ε/4) log₂(4 √n(ε/4) σ_1/ε + 1)`,
where `{n : σ_n > ε} = {0, …, n(ε) - 1}` in Lean (`setOf_lt_eq_range`).
The first inequality is `lem:EllipsoidLower`, the second one `lem:EllipsoidUpper`. -/
theorem ellipsoidEntropy [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℝ e)
    {σ : ℕ → ℝ} (hσ : IsSemiAxes σ) :
    IsCompact (ellipsoid e σ) ∧ ∀ ε : ℝ, 0 < ε → ε < σ 0 →
      ∃ K : ℕ, coveringNumber ε (ellipsoid e σ) = K ∧
        ∑ n ∈ Finset.range (countingFn σ ε), Real.logb 2 (σ n / ε) ≤ Real.logb 2 K ∧
        Real.logb 2 K ≤ (countingFn σ (ε / 4) : ℝ) *
          Real.logb 2 (4 * √(countingFn σ (ε / 4) : ℝ) * σ 0 / ε + 1) := by
  refine ⟨isCompact_ellipsoid he hσ, fun ε hε hεσ => ?_⟩
  obtain ⟨K, hK, hup⟩ := ellipsoidUpper he hσ hε hεσ
  exact ⟨K, hK, (ellipsoidLower he hσ hε hεσ hK).2, hup⟩

/-- `cor:EllipsoidEntropy` in exactly the form of the hypothesis `hEntropy` of
`optimalExponentFF` (`ThesisLean/DecayAndFFExponent.lean`): compactness and the upper bound of
`eq:EllipsoidEntropy`. -/
theorem ellipsoidEntropy_hEntropy [CompleteSpace H] :
    ∀ (e : ℕ → H) (σ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes σ →
      IsCompact (ellipsoid e σ) ∧ ∀ ε : ℝ, 0 < ε → ε < σ 0 →
        ∃ N : ℕ, coveringNumber ε (ellipsoid e σ) = N ∧
          Real.logb 2 N ≤ (countingFn σ (ε / 4) : ℝ) *
            Real.logb 2 (4 * √(countingFn σ (ε / 4) : ℝ) * σ 0 / ε + 1) :=
  fun _ _ he hσ => ⟨isCompact_ellipsoid he hσ, fun _ hε hεσ => ellipsoidUpper he hσ hε hεσ⟩

end EllipsoidCovering

end Thesis
