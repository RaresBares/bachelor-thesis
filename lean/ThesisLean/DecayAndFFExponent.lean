/-
Corollary (Decay of the Singular Values), proofs/14_NFSingularValues.tex,
label `cor:NFSingularValuesAsymptotic`.

Let `k, a, Z ∈ ℝ_{>0}` and `R ∈ ℝ` with `R ≥ a` be fixed.  Then, as `ℓ → ∞`,
  `σ^TE_ℓ(R) ≃ Z k a^{3/2} / ((2ℓ+1) √(2ℓ+3)) · (a/R)^ℓ ∼ Z k a^{3/2} / (2√2) · ℓ^{-3/2} (a/R)^ℓ`
                                                                   (`eq:NF_sv_TE_asym`),
  `σ^TM_ℓ(R) ≃ Z √a / (kR) · √(ℓ(ℓ+1)/(2ℓ+1)) · (a/R)^ℓ ∼ Z √a / (√2 kR) · ℓ^{1/2} (a/R)^ℓ`
                                                                   (`eq:NF_sv_TM_asym`).
Both `≃` and `∼` are the asymptotic equivalence of sequences
(`def:SequenceAsymptoticEquivalence`: `f_ℓ / g_ℓ → 1`, with `g_ℓ ≠ 0` for large `ℓ`); in Lean
both are `Asymptotics.IsEquivalent atTop` (`~[atTop]`), which is equivalent to `f_ℓ / g_ℓ → 1`
when `g_ℓ ≠ 0` eventually (`Asymptotics.isEquivalent_iff_tendsto_one`), and is obtained here
from `Asymptotics.isEquivalent_of_tendsto_one`.

Assumptions for the corollary.  As in `ThesisLean/LargeOrder.lean`, the spherical Bessel
functions are arbitrary functions `j y : ℕ → ℝ → ℝ`, `h_ℓ^(1) = hankel1 j y ℓ = j_ℓ + i y_ℓ`, and
the facts from Olver et al. (DLMF) cited by the proof of `lem:LargeOrder` are hypotheses:
* `hser`: Olver et al. (10.53.1), `j_ℓ(x) = x^ℓ ∑ₙ (-x²/2)ⁿ / (n! (2ℓ+2n+1)!!)` for `x > 0`;
* `hsum`: Olver et al. (10.49.17), (10.49.18),
  `j_ℓ(x)² + y_ℓ(x)² = ∑_{m=0}^ℓ s_m(ℓ+1/2) / x^(2m+2)` for `x > 0`;
* `hrec`, `hrecH`: the recurrence `eq:xf_derivative` (Olver et al. (10.51.2)) for `j` and for
  `h^(1)`, `(x f_ℓ)'(x) = x f_{ℓ-1}(x) - ℓ f_ℓ(x)` for `ℓ ≥ 1`, `x > 0`.
`lem:LargeOrder` itself is not assumed: its Lean form (`largeOrderBessel...`,
`largeOrderHankel...` in `ThesisLean/LargeOrder.lean`) is used.  The singular values are real
sequences `σTE σTM : ℕ → ℝ`, and the following thesis results are hypotheses:
* `hTE`, `hTM`: the explicit forms `eq:NF_sv_TE`, `eq:NF_sv_TM` for every `ℓ ≥ 1`
  (`thm:NFSingularValues` (iii) for `R > a`, and `def:NFSingularValuesBoundary` for `R = a`):
    `σ^TE_ℓ(R) = k² Z R |h_ℓ^(1)(kR)| √(∫₀^a j_ℓ(kr)² r² dr)`,
    `σ^TM_ℓ(R) = Z √(∫₀^a [(d/dr[r j_ℓ(kr)])² + ℓ(ℓ+1) j_ℓ(kr)²] dr)
                  · √(|d/dR[R h_ℓ^(1)(kR)]|² + ℓ(ℓ+1) |h_ℓ^(1)(kR)|²)`.
The chain rule `eq:NFChainRule`, the uniform error `eq:NFUniformError`, the integral bounds of
step "Insertion", the chains `eq:NF_sv_TE_asym_chain`, `eq:NF_sv_TM_asym_chain` and the powers
`eq:NF_degree_powers` are proved.  The integrability of the integrands (not discussed in the
thesis) is proved from `hrec` (continuity of `j_ℓ` on `(0, ∞)`) and the pointwise bounds.

Theorem (Optimal Exponent of the Far Fields), proofs/10_OptimalExponentFF.tex,
label `thm:OptimalExponentFF`.

Let `a, k, Z ∈ ℝ_{>0}`.  Then the set `FF(B_J)` of far fields is compact, and
  `L(ε, FF(B_J)) ∈ O(log³(1/ε))`,  `ε → 0`          (`eq:OptimalExponentFF_length`),
  `γ*(FF(B_J)) = ∞`                                   (`eq:OptimalExponentFF`).
The logarithm `log` is to base `2`.  The code length `L` and the optimal exponent `γ*` are those
of `ThesisLean/CodeLength.lean` (`def:CodeLength`), the covering number that of
`ThesisLean/CodeLengthCovering.lean` (`def:CoveringNumber`); `cor:CodeLengthCovering` is used
in its Lean form `codeLengthCovering_of_coveringNumber_eq`.

Assumptions for the theorem.  `H` is a real Hilbert space, the real far-field space
`H_∞^ℝ` (`def:RealFarFieldSpace`), and the far-field set is a set `K ⊆ H`.  By
`lem:RealFarFieldSpace`, compactness, covering numbers and code lengths are the same in `H_∞`
and `H_∞^ℝ`; in Lean they depend only on the norm of the one type `H`, so the complex space
`H_∞` is not modelled separately.  The ellipsoid `eq:ellipsoid`, the conditions `eq:SemiAxes`
and the counting function `eq:counting_function` (`def:Ellipsoid`) are defined below.  The
singular values `σ^TE_ℓ`, `σ^TM_ℓ` of the far-field operator are real sequences.  The following
thesis results are hypotheses:
* `hEntropy`: `cor:EllipsoidEntropy`, the compactness of every ellipsoid and the upper bound
  `log N(ε; E) ≤ n(ε/4) log(4 √n(ε/4) σ₁/ε + 1)` of `eq:EllipsoidEntropy` for
  `0 < ε < σ₁` (with a finite covering number); the lower bound is not used;
* `hGeom`: `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric`) for `q = 1/2`, in the form of
  the conclusion of its Lean version `ffSingularValuesGeometric`;
* `hEll`: `lem:FarFieldRealEllipsoid`, an orthonormal sequence `e_j`, semi axes `τ_j` with
  `eq:FFRealSemiAxes` and degrees `ℓ_j ≥ 1` such that `K` is the ellipsoid with semi axes `τ_j`
  along `e_j` (i), `τ_j ∈ {σ^TE_{ℓ_j}, σ^TM_{ℓ_j}}` (ii), and `#{j : ℓ_j = ℓ} = 4(2ℓ+1)` (iii).
The index `j ∈ ℕ = {1, 2, …}` of the thesis is `j - 1` in Lean, so `τ_1` is `τ 0`.
Everything else (nonemptiness, `eq:FFSemiAxisBound`, `eq:FFLambda`, `eq:FFCountBound`,
`eq:FFBitsPerDirection`, `eq:FFCodeLengthBound`, `eq:FFLambdaLog`, `eq:FFCodeLengthLog`,
`eq:FFExpSqueeze` and `γ* = ∞`) is proved.  The O-statement is given in the form of
`def:asymptotic_notation`: there are `M, ε₀ > 0` with `L(ε, K)` finite and
`L(ε, K) ≤ M log³(1/ε)` for `0 < ε < ε₀` (the proof gives `M = 65`).
-/
import ThesisLean.LargeOrder
import ThesisLean.NFSingularValuesTM
import ThesisLean.FFSingularValueBounds
import ThesisLean.CodeLengthTail

open Nat Filter Topology Asymptotics MeasureTheory Set
open scoped ENNReal

namespace Thesis

namespace NFDecay

/-- Squaring a relative error: `|u/g - 1| ≤ ε` implies `|u² - g²| ≤ (2ε + ε²) g²`. -/
theorem sq_relErr {u g ε : ℝ} (hg : g ≠ 0) (h : |u / g - 1| ≤ ε) :
    |u ^ 2 - g ^ 2| ≤ (2 * ε + ε ^ 2) * g ^ 2 := by
  set δ := u / g - 1 with hδ
  have hu : u = g * (1 + δ) := by rw [hδ]; field_simp; ring
  have h0 : 0 ≤ |δ| := abs_nonneg _
  rw [hu, show (g * (1 + δ)) ^ 2 - g ^ 2 = g ^ 2 * (2 * δ + δ ^ 2) by ring, abs_mul,
    abs_of_nonneg (sq_nonneg g), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg g)
  calc |2 * δ + δ ^ 2| ≤ |2 * δ| + |δ ^ 2| := abs_add_le _ _
    _ = 2 * |δ| + |δ| ^ 2 := by rw [abs_mul, abs_two, abs_pow]
    _ ≤ 2 * ε + ε ^ 2 := by gcongr

/-- The quotient of two integrals over `(0, a]` whose integrands differ pointwise by at most
`η` times the second (positive) integrand differs from `1` by at most `η`. -/
theorem integral_ratio {f ψ : ℝ → ℝ} {a η : ℝ} (ha : 0 < a)
    (hψ : IntervalIntegrable ψ volume 0 a) (hψpos : 0 < ∫ r in (0 : ℝ)..a, ψ r)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 a)))
    (hb : ∀ r ∈ Ioc 0 a, |f r - ψ r| ≤ η * ψ r) :
    |(∫ r in (0 : ℝ)..a, f r) / (∫ r in (0 : ℝ)..a, ψ r) - 1| ≤ η := by
  -- The integrand `f` is integrable, since it is dominated by `(1 + |η|) |ψ|`.
  have hfi : IntervalIntegrable f volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hψ).abs
    have hg : IntegrableOn (fun r => |ψ r| + |η| * |ψ r|) (Ioc 0 a) := h1.add (h1.const_mul |η|)
    refine hg.mono' hf ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun r hr => ?_
    have h2 := hb r hr
    have h3 : η * ψ r ≤ |η| * |ψ r| := by rw [← abs_mul]; exact le_abs_self _
    rw [Real.norm_eq_abs]
    calc |f r| = |(f r - ψ r) + ψ r| := by ring_nf
      _ ≤ |f r - ψ r| + |ψ r| := abs_add_le _ _
      _ ≤ |ψ r| + |η| * |ψ r| := by linarith
  have hdiff : |(∫ r in (0 : ℝ)..a, f r) - ∫ r in (0 : ℝ)..a, ψ r| ≤
      η * ∫ r in (0 : ℝ)..a, ψ r := by
    rw [← intervalIntegral.integral_sub hfi hψ, ← intervalIntegral.integral_const_mul,
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ha.le ?_ (hψ.const_mul η)
    exact Eventually.of_forall fun r hr => by rw [Real.norm_eq_abs]; exact hb r hr
  rw [div_sub_one hψpos.ne', abs_div, abs_of_pos hψpos, div_le_iff₀ hψpos]
  exact hdiff

/-- `(2ℓ+1)!! = (2ℓ+1) (2ℓ-1)!!`. -/
theorem dfac_succ (ℓ : ℕ) :
    (((2 * ℓ + 1)‼ : ℕ) : ℝ) = (2 * ℓ + 1) * (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by
  rw [Nat.doubleFactorial_add_one]; push_cast; ring

/-- The uniform relative error `ε_ℓ = 3 (e^{(ka)²/(2(2ℓ+1))} - 1)` (`eq:NFUniformError`). -/
noncomputable def unifErr (k a : ℝ) (ℓ : ℕ) : ℝ :=
  3 * (Real.exp ((k * a) ^ 2 / (2 * (2 * ℓ + 1))) - 1)

theorem unifErr_nonneg (k a : ℝ) (ℓ : ℕ) : 0 ≤ unifErr k a ℓ := by
  unfold unifErr
  have : 1 ≤ Real.exp ((k * a) ^ 2 / (2 * (2 * ℓ + 1))) := Real.one_le_exp (by positivity)
  linarith

/-- `ε_ℓ → 0` and hence `2ε_ℓ + ε_ℓ² → 0`. -/
theorem tendsto_unifErr (k a : ℝ) :
    Tendsto (fun ℓ => 2 * unifErr k a ℓ + unifErr k a ℓ ^ 2) atTop (𝓝 0) := by
  have h := (largeOrder_tendsto_exp_div_sub_one
    ((largeOrder_tendsto_affine (by norm_num : (0 : ℝ) < 4) 2).congr
      (fun ℓ => by ring : ∀ ℓ : ℕ, 4 * (ℓ : ℝ) + 2 = 2 * (2 * ℓ + 1))) ((k * a) ^ 2)).const_mul 3
  rw [mul_zero] at h
  have h2 := (h.const_mul 2).add (h.pow 2)
  simpa [unifErr] using h2

/-- For `x ∈ (0, ka]` the error bound `eq:LargeOrderBesselError` is at most `ε_ℓ`. -/
theorem besselErr_le {k a x : ℝ} (hx : 0 < x) (hxa : x ≤ k * a) (ℓ : ℕ) :
    Real.exp (x ^ 2 / (2 * (2 * ℓ + 3))) - 1 ≤ unifErr k a ℓ := by
  unfold unifErr
  have h1 : Real.exp (x ^ 2 / (2 * (2 * ℓ + 3))) ≤ Real.exp ((k * a) ^ 2 / (2 * (2 * ℓ + 1))) := by
    rw [Real.exp_le_exp]
    have : x ^ 2 ≤ (k * a) ^ 2 := pow_le_pow_left₀ hx.le hxa 2
    calc x ^ 2 / (2 * (2 * ℓ + 3)) ≤ (k * a) ^ 2 / (2 * (2 * ℓ + 3)) := by gcongr
      _ ≤ (k * a) ^ 2 / (2 * (2 * ℓ + 1)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
  have h2 : 1 ≤ Real.exp ((k * a) ^ 2 / (2 * (2 * ℓ + 1))) := Real.one_le_exp (by positivity)
  linarith

/-- For `x ∈ (0, ka]` the error bound `eq:LargeOrderBesselDerivError` is at most `ε_ℓ`. -/
theorem besselDerivErr_le {k a x : ℝ} (hx : 0 < x) (hxa : x ≤ k * a) (ℓ : ℕ) :
    3 * (Real.exp (x ^ 2 / (2 * (2 * ℓ + 1))) - 1) ≤ unifErr k a ℓ := by
  unfold unifErr
  have : Real.exp (x ^ 2 / (2 * (2 * ℓ + 1))) ≤ Real.exp ((k * a) ^ 2 / (2 * (2 * ℓ + 1))) := by
    rw [Real.exp_le_exp]
    have : x ^ 2 ≤ (k * a) ^ 2 := pow_le_pow_left₀ hx.le hxa 2
    gcongr
  linarith

/-- The integral of the TE approximation:
`∫₀^a k^(2ℓ)/((2ℓ+1)!!)² r^(2ℓ+2) dr = k^(2ℓ)/((2ℓ+1)!!)² · a^(2ℓ+3)/(2ℓ+3)`. -/
theorem integral_te (k a : ℝ) (ℓ : ℕ) :
    ∫ r in (0 : ℝ)..a, k ^ (2 * ℓ) / (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2 * r ^ (2 * ℓ + 2) =
      k ^ (2 * ℓ) / (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2 * (a ^ (2 * ℓ + 3) / (2 * ℓ + 3)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  rw [zero_pow (by omega), sub_zero]
  ring

/-- The integral of the TM approximation:
`∫₀^a c r^(2ℓ) dr = c a^(2ℓ+1)/(2ℓ+1)`. -/
theorem integral_tm (c a : ℝ) (ℓ : ℕ) :
    ∫ r in (0 : ℝ)..a, c * r ^ (2 * ℓ) = c * (a ^ (2 * ℓ + 1) / (2 * ℓ + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  rw [zero_pow (by omega), sub_zero]

/-- TE integral (step "Insertion" of the thesis proof): the quotient of
`∫₀^a j_ℓ(kr)² r² dr` and the integral of its approximation differs from `1` by at most
`2ε_ℓ + ε_ℓ²`. -/
theorem te_integral_ratio (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    |(∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2) /
        (∫ r in (0 : ℝ)..a, k ^ (2 * ℓ) / (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2 * r ^ (2 * ℓ + 2)) - 1|
      ≤ 2 * unifErr k a ℓ + unifErr k a ℓ ^ 2 := by
  set D : ℝ := (((2 * ℓ + 1)‼ : ℕ) : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast Nat.doubleFactorial_pos _
  apply integral_ratio ha
  · exact (continuous_const.mul (continuous_pow _)).intervalIntegrable (μ := volume) _ _
  · rw [integral_te]; positivity
  · have : ContinuousOn (fun r => j ℓ (k * r) ^ 2 * r ^ 2) (Ioc 0 a) := by
      intro r hr
      have hc := FFSVBounds.continuousAt_j j hrec ℓ hℓ (mul_pos hk hr.1)
      exact (((hc.comp (continuous_const.mul continuous_id).continuousAt).pow 2).mul
        ((continuous_pow 2).continuousAt)).continuousWithinAt
    exact this.aestronglyMeasurable measurableSet_Ioc
  · intro r hr
    have hx : 0 < k * r := mul_pos hk hr.1
    have hxa : k * r ≤ k * a := mul_le_mul_of_nonneg_left hr.2 hk.le
    have hg : (k * r) ^ ℓ / D ≠ 0 := by positivity
    -- The relative error `δ` of `eq:NFRelativeErrorFactor` satisfies `|δ| ≤ ε_ℓ`.
    have h1 : |j ℓ (k * r) / ((k * r) ^ ℓ / D) - 1| ≤ unifErr k a ℓ := by
      rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
      exact (largeOrderBesselError j hser ℓ hx).trans (besselErr_le hx hxa ℓ)
    -- Squaring (`eq:NFSquareBounds`) and multiplying by `r²`.
    have h2 := sq_relErr hg h1
    have hid : k ^ (2 * ℓ) / D ^ 2 * r ^ (2 * ℓ + 2) = ((k * r) ^ ℓ / D) ^ 2 * r ^ 2 := by
      ring
    rw [hid, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg r)

/-- `√(k^(2ℓ)/D² · a^(2ℓ+3)/(2ℓ+3)) = k^ℓ a^(ℓ+1) √a / (D √(2ℓ+3))`. -/
theorem sqrt_te {k a D : ℝ} (hk : 0 < k) (ha : 0 < a) (hD : 0 < D) (ℓ : ℕ) :
    √(k ^ (2 * ℓ) / D ^ 2 * (a ^ (2 * ℓ + 3) / (2 * ℓ + 3))) =
      k ^ ℓ * a ^ (ℓ + 1) * √a / (D * √(2 * ℓ + 3)) := by
  have h3 : (0 : ℝ) < 2 * ℓ + 3 := by positivity
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs3 : 0 < √(2 * (ℓ : ℝ) + 3) := Real.sqrt_pos.mpr h3
  field_simp
  rw [Real.sq_sqrt h3.le, Real.sq_sqrt ha.le]
  ring

/-- **Corollary (Decay of the Singular Values)**, `cor:NFSingularValuesAsymptotic`, first
relation of `eq:NF_sv_TE_asym`:
`σ^TE_ℓ(R) ≃ Z k a^{3/2} / ((2ℓ+1) √(2ℓ+3)) · (a/R)^ℓ`. -/
theorem nfSVAsymptoticTE (j y : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {k a Z R : ℝ} (hk : 0 < k) (ha : 0 < a) (hZ : 0 < Z) (haR : a ≤ R)
    (σTE : ℕ → ℝ)
    (hTE : ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ = k ^ 2 * Z * R * ‖hankel1 j y ℓ (k * R)‖ *
      √(∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)) :
    σTE ~[atTop] fun ℓ : ℕ =>
      Z * k * a ^ ((3 : ℝ) / 2) / ((2 * ℓ + 1) * √(2 * ℓ + 3)) * (a / R) ^ ℓ := by
  have hR : 0 < R := ha.trans_le haR
  set x := k * R with hxdef
  have hx : 0 < x := mul_pos hk hR
  -- `|h_ℓ^(1)(kR)| ≃ (2ℓ-1)!!/(kR)^{ℓ+1}` (`eq:LargeOrderHankel`).
  have hA : Tendsto (fun ℓ : ℕ => ‖hankel1 j y ℓ x‖ / (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)))
      atTop (𝓝 1) := largeOrderHankel j y hsum hx
  -- The integral in `eq:NF_sv_TE` and the integral of its approximation.
  have hB : Tendsto (fun ℓ : ℕ => (∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2) /
      (∫ r in (0 : ℝ)..a, k ^ (2 * ℓ) / (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2 * r ^ (2 * ℓ + 2)))
      atTop (𝓝 1) :=
    largeOrder_tendsto_one_of_abs_sub_le (tendsto_unifErr k a)
      ((eventually_ge_atTop 1).mono fun ℓ hℓ => te_integral_ratio j hser hrec hk ha ℓ hℓ)
  -- Square roots and products preserve `≃` (`eq:NF_sv_TE_asym_chain`).
  have hlim := hA.mul ((Real.continuous_sqrt.tendsto 1).comp hB)
  rw [Real.sqrt_one, mul_one] at hlim
  refine isEquivalent_of_tendsto_one (hlim.congr' ((eventually_ge_atTop 1).mono fun ℓ hℓ => ?_))
  simp only [Function.comp_apply, Pi.div_apply]
  have hL : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hD : (0 : ℝ) < (((2 * ℓ + 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have h3 : 0 < √(2 * (ℓ : ℝ) + 3) := Real.sqrt_pos.mpr (by positivity)
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  rw [hTE ℓ hℓ, integral_te, Real.sqrt_div' _ (by positivity), sqrt_te hk ha hD,
    FFSVBounds.rpow_three_halves_eq_mul_sqrt ha, dfac_succ, hxdef, div_pow]
  rw [dfac_succ] at hD
  set I := √(∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2)
  set h := ‖hankel1 j y ℓ (k * R)‖
  field_simp
  ring

/-- TM integral (step "Insertion" of the thesis proof): the quotient of the integral in
`eq:NF_sv_TM` and the integral of its approximation
`((ℓ+1)² + ℓ(ℓ+1)) (kr)^(2ℓ)/((2ℓ+1)!!)²` differs from `1` by at most `2ε_ℓ + ε_ℓ²`. -/
theorem tm_integral_ratio (j : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    |(∫ r in (0 : ℝ)..a,
          (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2)) /
        (∫ r in (0 : ℝ)..a, ((ℓ + 1) ^ 2 + (ℓ : ℝ) * (ℓ + 1)) * k ^ (2 * ℓ) /
          (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2 * r ^ (2 * ℓ)) - 1|
      ≤ 2 * unifErr k a ℓ + unifErr k a ℓ ^ 2 := by
  set D : ℝ := (((2 * ℓ + 1)‼ : ℕ) : ℝ) with hDdef
  have hD : 0 < D := by rw [hDdef]; exact_mod_cast Nat.doubleFactorial_pos _
  set η := 2 * unifErr k a ℓ + unifErr k a ℓ ^ 2
  have hη : 0 ≤ η := by have := unifErr_nonneg k a ℓ; positivity
  have hn : (0 : ℝ) ≤ (ℓ : ℝ) * (ℓ + 1) := by positivity
  apply integral_ratio ha
  · exact (continuous_const.mul (continuous_pow _)).intervalIntegrable (μ := volume) _ _
  · rw [integral_tm]; positivity
  · have h1 : AEStronglyMeasurable (fun r => deriv (fun s => s * j ℓ (k * s)) r ^ 2)
        (volume.restrict (Ioc 0 a)) :=
      ((measurable_deriv _).pow_const 2).aestronglyMeasurable
    have h2 : ContinuousOn (fun r => (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2) (Ioc 0 a) := by
      intro r hr
      have hc := FFSVBounds.continuousAt_j j hrec ℓ hℓ (mul_pos hk hr.1)
      exact (continuousAt_const.mul
        ((hc.comp (continuous_const.mul continuous_id).continuousAt).pow 2)).continuousWithinAt
    exact h1.add (h2.aestronglyMeasurable measurableSet_Ioc)
  · intro r hr
    have hx : 0 < k * r := mul_pos hk hr.1
    have hxa : k * r ≤ k * a := mul_le_mul_of_nonneg_left hr.2 hk.le
    -- The chain rule `eq:NFChainRule`.
    rw [FFSVBounds.radial_deriv j hrec ℓ hℓ hk hr.1]
    set d := deriv (fun t => t * j ℓ t) (k * r)
    have hg1 : ((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D ≠ 0 := by positivity
    have hg2 : (k * r) ^ ℓ / D ≠ 0 := by positivity
    -- The relative errors of both relations in `eq:LargeOrderBessel` are at most `ε_ℓ`.
    have e1 : |d / (((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) - 1| ≤ unifErr k a ℓ := by
      rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
      exact (largeOrderBesselDerivError j hser hrec ℓ hℓ hx).trans (besselDerivErr_le hx hxa ℓ)
    have e2 : |j ℓ (k * r) / ((k * r) ^ ℓ / D) - 1| ≤ unifErr k a ℓ := by
      rw [div_div_eq_mul_div, mul_div_assoc, mul_comm]
      exact (largeOrderBesselError j hser ℓ hx).trans (besselErr_le hx hxa ℓ)
    -- Squaring (`eq:NFSquareBounds`).
    have s1 := sq_relErr hg1 e1
    have s2 := sq_relErr hg2 e2
    have hid : ((ℓ + 1) ^ 2 + (ℓ : ℝ) * (ℓ + 1)) * k ^ (2 * ℓ) / D ^ 2 * r ^ (2 * ℓ) =
        (((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) ^ 2 + (ℓ : ℝ) * (ℓ + 1) * ((k * r) ^ ℓ / D) ^ 2 := by
      ring
    rw [hid]
    calc |d ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2 -
          ((((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) ^ 2 + (ℓ : ℝ) * (ℓ + 1) * ((k * r) ^ ℓ / D) ^ 2)|
        = |(d ^ 2 - (((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) ^ 2) +
            (ℓ : ℝ) * (ℓ + 1) * (j ℓ (k * r) ^ 2 - ((k * r) ^ ℓ / D) ^ 2)| := by ring_nf
      _ ≤ |d ^ 2 - (((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) ^ 2| +
            (ℓ : ℝ) * (ℓ + 1) * |j ℓ (k * r) ^ 2 - ((k * r) ^ ℓ / D) ^ 2| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hn]
      _ ≤ η * (((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) ^ 2 +
            (ℓ : ℝ) * (ℓ + 1) * (η * ((k * r) ^ ℓ / D) ^ 2) := by gcongr
      _ = η * ((((ℓ : ℝ) + 1) * (k * r) ^ ℓ / D) ^ 2 +
            (ℓ : ℝ) * (ℓ + 1) * ((k * r) ^ ℓ / D) ^ 2) := by ring

/-- A weighted mean of `u` and `v` with nonnegative weights differs from `1` by at most
`|u - 1| + |v - 1|`. -/
theorem weighted_mean {m n u v : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hmn : 0 < m + n) :
    |(m * u + n * v) / (m + n) - 1| ≤ |u - 1| + |v - 1| := by
  rw [div_sub_one hmn.ne', abs_div, abs_of_pos hmn, div_le_iff₀ hmn]
  calc |m * u + n * v - (m + n)| = |m * (u - 1) + n * (v - 1)| := by ring_nf
    _ ≤ m * |u - 1| + n * |v - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hn]
    _ ≤ (|u - 1| + |v - 1|) * (m + n) := by
        nlinarith [abs_nonneg (u - 1), abs_nonneg (v - 1)]

/-- The product of the square roots of the two approximations in `eq:NF_sv_TM_asym_chain`. -/
theorem sqrt_tm {k a R L : ℝ} (hk : 0 < k) (ha : 0 < a) (hR : 0 < R) (hL : 0 < L) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    √(((ℓ + 1) ^ 2 + (ℓ : ℝ) * (ℓ + 1)) * k ^ (2 * ℓ) / ((2 * ℓ + 1) * L) ^ 2 *
        (a ^ (2 * ℓ + 1) / (2 * ℓ + 1))) *
      √(((ℓ : ℝ) ^ 2 + ℓ * (ℓ + 1)) * (L / (k * R) ^ (ℓ + 1)) ^ 2) =
      √a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ := by
  have h1 : (0 : ℝ) < 2 * ℓ + 1 := by positivity
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hq : (0 : ℝ) ≤ (ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1) := by positivity
  have e : √a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ *
      (√a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ) =
      (√a * √a) / (k * R) ^ 2 * (√((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) *
        √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1))) * (a / R) ^ (2 * ℓ) := by ring
  rw [e, Real.mul_self_sqrt ha.le, Real.mul_self_sqrt hq]
  simp only [div_pow, mul_pow]
  field_simp
  ring

/-- **Corollary (Decay of the Singular Values)**, `cor:NFSingularValuesAsymptotic`, first
relation of `eq:NF_sv_TM_asym`:
`σ^TM_ℓ(R) ≃ Z √a / (kR) · √(ℓ(ℓ+1)/(2ℓ+1)) · (a/R)^ℓ`. -/
theorem nfSVAsymptoticTM (j y : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (hrecH : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t)
        ((x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x) x)
    {k a Z R : ℝ} (hk : 0 < k) (ha : 0 < a) (hZ : 0 < Z) (haR : a ≤ R)
    (σTM : ℕ → ℝ)
    (hTM : ∀ ℓ : ℕ, 1 ≤ ℓ → σTM ℓ = Z *
      √(∫ r in (0 : ℝ)..a,
        (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2)) *
      √(‖deriv (fun s : ℝ => (s : ℂ) * hankel1 j y ℓ (k * s)) R‖ ^ 2 +
        (ℓ : ℝ) * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2)) :
    σTM ~[atTop] fun ℓ : ℕ =>
      Z * √a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ := by
  have hR : 0 < R := ha.trans_le haR
  set x := k * R with hxdef
  have hx : 0 < x := mul_pos hk hR
  -- `eq:LargeOrderHankel` at `x = kR`, for `|h_ℓ^(1)|` and for `|(x h_ℓ^(1))'|`.
  have hq : Tendsto (fun ℓ : ℕ => ‖hankel1 j y ℓ x‖ / (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)))
      atTop (𝓝 1) := largeOrderHankel j y hsum hx
  have hp : Tendsto (fun ℓ : ℕ => ‖deriv (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) x‖ /
      (ℓ * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1))) atTop (𝓝 1) :=
    largeOrderHankelDeriv j y hsum hrecH hx
  -- Insertion into the sum in `eq:NF_sv_TM`.
  have hb : Tendsto (fun ℓ : ℕ =>
      |(‖deriv (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) x‖ /
        (ℓ * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1))) ^ 2 - 1| +
      |(‖hankel1 j y ℓ x‖ / (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1))) ^ 2 - 1|) atTop (𝓝 0) := by
    have h1 := (((hp.pow 2).sub_const 1).abs).add (((hq.pow 2).sub_const 1).abs)
    simpa using h1
  have hS : Tendsto (fun ℓ : ℕ =>
      (‖deriv (fun s : ℝ => (s : ℂ) * hankel1 j y ℓ (k * s)) R‖ ^ 2 +
        (ℓ : ℝ) * (ℓ + 1) * ‖hankel1 j y ℓ x‖ ^ 2) /
      (((ℓ : ℝ) ^ 2 + ℓ * (ℓ + 1)) * (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)) ^ 2)) atTop (𝓝 1) := by
    refine largeOrder_tendsto_one_of_abs_sub_le hb ((eventually_ge_atTop 1).mono fun ℓ hℓ => ?_)
    -- The chain rule `eq:NFChainRule`.
    have hdh : deriv (fun s : ℝ => (s : ℂ) * hankel1 j y ℓ (k * s)) R =
        deriv (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) x :=
      (NFSVTM.chainRule j y ℓ k R hk _ (hrecH ℓ hℓ x hx)).deriv.trans
        (hrecH ℓ hℓ x hx).deriv.symm
    rw [hdh]
    have hL : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    set P := ‖deriv (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) x‖
    set Q := ‖hankel1 j y ℓ x‖
    set L := (((2 * ℓ - 1)‼ : ℕ) : ℝ)
    have e : (P ^ 2 + (ℓ : ℝ) * (ℓ + 1) * Q ^ 2) / (((ℓ : ℝ) ^ 2 + ℓ * (ℓ + 1)) *
        (L / x ^ (ℓ + 1)) ^ 2) = ((ℓ : ℝ) ^ 2 * (P / (ℓ * L / x ^ (ℓ + 1))) ^ 2 +
          (ℓ : ℝ) * (ℓ + 1) * (Q / (L / x ^ (ℓ + 1))) ^ 2) / ((ℓ : ℝ) ^ 2 + ℓ * (ℓ + 1)) := by
      field_simp
    rw [e]
    exact weighted_mean (by positivity) (by positivity) (by positivity)
  -- The integral in `eq:NF_sv_TM` and the integral of its approximation.
  have hI : Tendsto (fun ℓ : ℕ => (∫ r in (0 : ℝ)..a,
        (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2)) /
      (∫ r in (0 : ℝ)..a, ((ℓ + 1) ^ 2 + (ℓ : ℝ) * (ℓ + 1)) * k ^ (2 * ℓ) /
          (((2 * ℓ + 1)‼ : ℕ) : ℝ) ^ 2 * r ^ (2 * ℓ))) atTop (𝓝 1) :=
    largeOrder_tendsto_one_of_abs_sub_le (tendsto_unifErr k a)
      ((eventually_ge_atTop 1).mono fun ℓ hℓ => tm_integral_ratio j hser hrec hk ha ℓ hℓ)
  -- Square roots and products preserve `≃` (`eq:NF_sv_TM_asym_chain`).
  have hlim := ((Real.continuous_sqrt.tendsto 1).comp hI).mul
    ((Real.continuous_sqrt.tendsto 1).comp hS)
  rw [Real.sqrt_one, mul_one] at hlim
  refine isEquivalent_of_tendsto_one (hlim.congr' ((eventually_ge_atTop 1).mono fun ℓ hℓ => ?_))
  simp only [Function.comp_apply, Pi.div_apply]
  have hL : (0 : ℝ) < (((2 * ℓ - 1)‼ : ℕ) : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [hTM ℓ hℓ, integral_tm, dfac_succ,
    Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ (by positivity)]
  have key := sqrt_tm hk ha hR hL ℓ hℓ
  rw [← hxdef] at key
  set G := √(((ℓ + 1) ^ 2 + (ℓ : ℝ) * (ℓ + 1)) * k ^ (2 * ℓ) /
      ((2 * ℓ + 1) * (((2 * ℓ - 1)‼ : ℕ) : ℝ)) ^ 2 * (a ^ (2 * ℓ + 1) / (2 * ℓ + 1)))
  set E := √(((ℓ : ℝ) ^ 2 + ℓ * (ℓ + 1)) * ((((2 * ℓ - 1)‼ : ℕ) : ℝ) / x ^ (ℓ + 1)) ^ 2)
  have hG : 0 < G := Real.sqrt_pos.mpr (by positivity)
  have hE : 0 < E := Real.sqrt_pos.mpr (by positivity)
  rw [show Z * √a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ =
    Z * (G * E) by rw [key]; ring]
  set I := √(∫ r in (0 : ℝ)..a,
        (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2))
  field_simp

/-- **Corollary (Decay of the Singular Values)**, `cor:NFSingularValuesAsymptotic`, step
"Powers of the Degree", TE case: `(2ℓ+1) √(2ℓ+3) ∼ 2√2 ℓ^{3/2}` (`eq:NF_degree_powers`),
so `c/((2ℓ+1)√(2ℓ+3)) ρ^ℓ ∼ c/(2√2) ℓ^{-3/2} ρ^ℓ` for `c, ρ ≠ 0`. -/
theorem powers_te {c ρ : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) :
    (fun ℓ : ℕ => c / ((2 * ℓ + 1) * √(2 * ℓ + 3)) * ρ ^ ℓ) ~[atTop]
      fun ℓ : ℕ => c / (2 * √2) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * ρ ^ ℓ := by
  have h1 := tendsto_natCast_div_add_atTop (1 / 2 : ℝ)
  have h2 := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (3 / 2 : ℝ))
  rw [Real.sqrt_one] at h2
  have hlim := h1.mul h2
  rw [mul_one] at hlim
  refine isEquivalent_of_tendsto_one (hlim.congr' ((eventually_ge_atTop 1).mono fun ℓ hℓ => ?_))
  simp only [Function.comp_apply, Pi.div_apply]
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hs : 0 < √(ℓ : ℝ) := Real.sqrt_pos.mpr hl
  have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have hs3 : 0 < √((ℓ : ℝ) + 3 / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.rpow_neg hl.le, FFSVBounds.rpow_three_halves_eq_mul_sqrt hl,
    Real.sqrt_div' _ (by positivity),
    show (2 : ℝ) * ℓ + 3 = 2 * (ℓ + 3 / 2) by ring, Real.sqrt_mul (by norm_num)]
  field_simp

/-- **Corollary (Decay of the Singular Values)**, `cor:NFSingularValuesAsymptotic`, step
"Powers of the Degree", TM case: `ℓ(ℓ+1)/(2ℓ+1) ∼ ℓ/2` (`eq:NF_degree_powers`), so
`c √(ℓ(ℓ+1)/(2ℓ+1)) ρ^ℓ ∼ c/√2 · ℓ^{1/2} ρ^ℓ` for `c, ρ ≠ 0`. -/
theorem powers_tm {c ρ : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) :
    (fun ℓ : ℕ => c * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * ρ ^ ℓ) ~[atTop]
      fun ℓ : ℕ => c / √2 * (ℓ : ℝ) ^ (1 / 2 : ℝ) * ρ ^ ℓ := by
  -- `(ℓ+1)/(ℓ+1/2) → 1`.
  have h0 : Tendsto (fun ℓ : ℕ => ((ℓ : ℝ) + 1) / (ℓ + 1 / 2)) atTop (𝓝 1) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_div_add_atTop (-1 / 2 : ℝ))
    refine this.congr fun ℓ => ?_
    push_cast; ring_nf
  have hlim := (Real.continuous_sqrt.tendsto 1).comp h0
  rw [Real.sqrt_one] at hlim
  refine isEquivalent_of_tendsto_one (hlim.congr' ((eventually_ge_atTop 1).mono fun ℓ hℓ => ?_))
  simp only [Function.comp_apply, Pi.div_apply]
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hs : 0 < √(ℓ : ℝ) := Real.sqrt_pos.mpr hl
  have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  rw [← Real.sqrt_eq_rpow]
  calc √(((ℓ : ℝ) + 1) / (ℓ + 1 / 2)) = √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1) * 2 / ℓ) := by
        congr 1; field_simp
    _ = √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * √2 / √ℓ := by
        rw [Real.sqrt_div' _ hl.le, Real.sqrt_mul (by positivity)]
    _ = _ := by field_simp

end NFDecay

/-! ### Corollary `cor:NFSingularValuesAsymptotic` -/

/-- **Corollary (Decay of the Singular Values)**, `cor:NFSingularValuesAsymptotic`
(`eq:NF_sv_TE_asym`, `eq:NF_sv_TM_asym`): for `R ≥ a`, as `ℓ → ∞`,
`σ^TE_ℓ(R) ≃ Z k a^{3/2} / ((2ℓ+1) √(2ℓ+3)) (a/R)^ℓ ∼ Z k a^{3/2} / (2√2) ℓ^{-3/2} (a/R)^ℓ`,
`σ^TM_ℓ(R) ≃ Z √a / (kR) √(ℓ(ℓ+1)/(2ℓ+1)) (a/R)^ℓ ∼ Z √a / (√2 kR) ℓ^{1/2} (a/R)^ℓ`.
Both `≃` and `∼` are `Asymptotics.IsEquivalent` (`def:SequenceAsymptoticEquivalence`); by
`IsEquivalent.trans` the singular values are also equivalent to the right-most expressions. -/
theorem nfSingularValuesAsymptotic (j y : ℕ → ℝ → ℝ)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (hrecH : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t)
        ((x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x) x)
    {k a Z R : ℝ} (hk : 0 < k) (ha : 0 < a) (hZ : 0 < Z) (haR : a ≤ R)
    (σTE σTM : ℕ → ℝ)
    -- `eq:NF_sv_TE` (`thm:NFSingularValues` (iii) for `R > a`, `def:NFSingularValuesBoundary`
    -- for `R = a`)
    (hTE : ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ = k ^ 2 * Z * R * ‖hankel1 j y ℓ (k * R)‖ *
      √(∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2))
    -- `eq:NF_sv_TM` (`thm:NFSingularValues` (iii) for `R > a`, `def:NFSingularValuesBoundary`
    -- for `R = a`)
    (hTM : ∀ ℓ : ℕ, 1 ≤ ℓ → σTM ℓ = Z *
      √(∫ r in (0 : ℝ)..a,
        (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2)) *
      √(‖deriv (fun s : ℝ => (s : ℂ) * hankel1 j y ℓ (k * s)) R‖ ^ 2 +
        (ℓ : ℝ) * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2)) :
    (σTE ~[atTop] fun ℓ : ℕ =>
      Z * k * a ^ ((3 : ℝ) / 2) / ((2 * ℓ + 1) * √(2 * ℓ + 3)) * (a / R) ^ ℓ) ∧
    ((fun ℓ : ℕ => Z * k * a ^ ((3 : ℝ) / 2) / ((2 * ℓ + 1) * √(2 * ℓ + 3)) * (a / R) ^ ℓ)
      ~[atTop] fun ℓ : ℕ =>
        Z * k * a ^ ((3 : ℝ) / 2) / (2 * √2) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) * (a / R) ^ ℓ) ∧
    (σTM ~[atTop] fun ℓ : ℕ =>
      Z * √a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ) ∧
    ((fun ℓ : ℕ => Z * √a / (k * R) * √((ℓ : ℝ) * (ℓ + 1) / (2 * ℓ + 1)) * (a / R) ^ ℓ)
      ~[atTop] fun ℓ : ℕ => Z * √a / (√2 * k * R) * (ℓ : ℝ) ^ (1 / 2 : ℝ) * (a / R) ^ ℓ) := by
  have hR : 0 < R := ha.trans_le haR
  have hρ : a / R ≠ 0 := (div_pos ha hR).ne'
  refine ⟨NFDecay.nfSVAsymptoticTE j y hser hsum hrec hk ha hZ haR σTE hTE,
    NFDecay.powers_te (by positivity) hρ,
    NFDecay.nfSVAsymptoticTM j y hser hsum hrec hrecH hk ha hZ haR σTM hTM, ?_⟩
  -- Step "Powers of the Degree", TM case.
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  refine (NFDecay.powers_tm (c := Z * √a / (k * R)) (by positivity) hρ).congr_right
    (Eventually.of_forall fun ℓ => ?_)
  simp only
  ring

/-! ### Theorem `thm:OptimalExponentFF` -/

section FarField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The conditions `eq:SemiAxes` on semi axes: `σ_1 ≥ σ_2 ≥ … > 0` and `σ_n → 0`
(`def:Ellipsoid`; the index `n ∈ ℕ = {1, 2, …}` of the thesis is `n - 1` in Lean). -/
def IsSemiAxes (σ : ℕ → ℝ) : Prop :=
  Antitone σ ∧ (∀ n, 0 < σ n) ∧ Tendsto σ atTop (𝓝 0)

/-- The ellipsoid with semi axes `σ_n` along `e_n` (`eq:ellipsoid`, `def:Ellipsoid`):
the elements `∑ α_n e_n` with `α_n ∈ ℝ` and `∑ α_n² / σ_n² ≤ 1`. -/
def ellipsoid (e : ℕ → H) (σ : ℕ → ℝ) : Set H :=
  {f | ∃ α : ℕ → ℝ, HasSum (fun n => α n • e n) f ∧
    Summable (fun n => α n ^ 2 / σ n ^ 2) ∧ ∑' n, α n ^ 2 / σ n ^ 2 ≤ 1}

/-- The counting function `n(δ) = #{n : σ_n > δ}` (`eq:counting_function`, `def:Ellipsoid`). -/
noncomputable def countingFn (σ : ℕ → ℝ) (δ : ℝ) : ℕ :=
  Set.ncard {n | δ < σ n}

namespace FFExponent

/-- The zero element lies in every ellipsoid (all coefficients vanish). -/
theorem zero_mem_ellipsoid (e : ℕ → H) (σ : ℕ → ℝ) : (0 : H) ∈ ellipsoid e σ :=
  ⟨0, by simp, by simp, by simp⟩

/-- `1 + 3 + … `: `∑_{ℓ=1}^N 4(2ℓ+1) = 4 N (N+2) = 4((N+1)² - 1)`. -/
theorem sum_four_odd (N : ℕ) : ∑ ℓ ∈ Finset.Icc 1 N, 4 * (2 * ℓ + 1) = 4 * N * (N + 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- `log₂ x ≤ x` for `x > 0`, since `2^x = e^{x ln 2} ≥ 1 + x ln 2 + (x ln 2)²/2 > x`. -/
theorem logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  rw [Real.logb_le_iff_le_rpow one_lt_two hx, Real.rpow_def_of_pos two_pos]
  have hc := Real.log_two_gt_d9
  have hq := Real.quadratic_le_exp_of_nonneg
    (mul_nonneg (Real.log_nonneg one_le_two) hx.le : 0 ≤ Real.log 2 * x)
  nlinarith [sq_nonneg (Real.log 2 * x - 1)]

/-- The bound `eq:FFBitsPerDirection`: `log((λ+1) 2^λ + 1) ≤ 2(λ+1)` for `λ ≥ 0`. -/
theorem bitsPerDirection {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.logb 2 ((lam + 1) * (2 : ℝ) ^ lam + 1) ≤ 2 * (lam + 1) := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ lam := Real.one_le_rpow one_le_two hlam
  have h1 : 1 ≤ (lam + 1) * (2 : ℝ) ^ lam := by nlinarith
  calc Real.logb 2 ((lam + 1) * (2 : ℝ) ^ lam + 1)
      ≤ Real.logb 2 (2 * ((lam + 1) * (2 : ℝ) ^ lam)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    _ = 1 + Real.logb 2 (lam + 1) + lam := by
        rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_mul (by positivity)
          (by positivity), Real.logb_self_eq_one one_lt_two, Real.logb_rpow (by norm_num)
          (by norm_num)]
        ring
    _ ≤ 2 * (lam + 1) := by linarith [logb_two_le_self (by linarith : 0 < lam + 1)]

/-- Step "Counting" (`eq:FFCountBound`): if every semi axis satisfies `τ_j ≤ C 2^{-ℓ_j}`
(`eq:FFSemiAxisBound`) and there are `4(2ℓ+1)` semi axes of degree `ℓ`, then
`n(ε/4) ≤ 4 (λ+1)²` with `λ = log(4C/ε) ≥ 0`. -/
theorem countBound {τ : ℕ → ℝ} {deg : ℕ → ℕ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hdeg : ∀ i, 1 ≤ deg i) (hcard : ∀ ℓ : ℕ, 1 ≤ ℓ → Set.ncard {i | deg i = ℓ} = 4 * (2 * ℓ + 1))
    (hτC : ∀ i, τ i ≤ C * (1 / 2) ^ deg i) (hlam : 0 ≤ Real.logb 2 (4 * C / ε)) :
    (countingFn τ (ε / 4) : ℝ) ≤ 4 * (Real.logb 2 (4 * C / ε) + 1) ^ 2 := by
  set lam := Real.logb 2 (4 * C / ε) with hlamdef
  set N := ⌊lam⌋₊
  -- Every semi axis larger than `ε/4` has degree `ℓ_j < λ`, hence `ℓ_j ≤ N`.
  have hdegN : ∀ i, ε / 4 < τ i → deg i ≤ N := by
    intro i hi
    have h1 : ε / 4 < C * (1 / 2) ^ deg i := hi.trans_le (hτC i)
    have h2 : (2 : ℝ) ^ ((deg i : ℕ) : ℝ) < 4 * C / ε := by
      rw [Real.rpow_natCast, lt_div_iff₀ hε]
      have hp : (0 : ℝ) < 2 ^ deg i := by positivity
      rw [one_div_pow, mul_one_div, lt_div_iff₀ hp] at h1
      linarith [show (2 : ℝ) ^ deg i * ε = 4 * (ε / 4 * 2 ^ deg i) by ring]
    have h3 : ((deg i : ℕ) : ℝ) < lam := (Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr h2
    exact Nat.le_floor h3.le
  -- The sets of semi axes of one degree are finite.
  have hfin : ∀ ℓ : ℕ, {i | deg i = ℓ}.Finite := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · refine Set.finite_empty.subset fun i hi => absurd (hdeg i) ?_
      rw [show deg i = ℓ from hi, h]; omega
    · exact Set.finite_of_ncard_pos (by rw [hcard ℓ h]; positivity)
  classical
  set U : Finset ℕ := (Finset.Icc 1 N).biUnion fun ℓ => (hfin ℓ).toFinset
  have hsub : {i | ε / 4 < τ i} ⊆ ↑U := by
    intro i hi
    simp only [U, Finset.coe_biUnion, Finset.coe_Icc, Set.Finite.coe_toFinset, mem_iUnion,
      exists_prop, Set.mem_Icc]
    exact ⟨deg i, ⟨hdeg i, hdegN i hi⟩, rfl⟩
  have hcount : countingFn τ (ε / 4) ≤ 4 * N * (N + 2) := by
    calc countingFn τ (ε / 4) ≤ (↑U : Set ℕ).ncard := Set.ncard_le_ncard hsub U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 N, (hfin ℓ).toFinset.card := Finset.card_biUnion_le
      _ = ∑ ℓ ∈ Finset.Icc 1 N, 4 * (2 * ℓ + 1) := by
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          rw [← Set.ncard_eq_toFinset_card _ (hfin ℓ), hcard ℓ (Finset.mem_Icc.mp hℓ).1]
      _ = 4 * N * (N + 2) := sum_four_odd N
  have hN : (N : ℝ) ≤ lam := Nat.floor_le hlam
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  calc (countingFn τ (ε / 4) : ℝ) ≤ ((4 * N * (N + 2) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ = 4 * ((N + 1) ^ 2 - 1) := by push_cast; ring
    _ ≤ 4 * (lam + 1) ^ 2 := by nlinarith

end FFExponent

/-- **Theorem (Optimal Exponent of the Far Fields)**, `thm:OptimalExponentFF`:
the set `K = FF(B_J)` of far fields is compact, `L(ε, K) ∈ O(log³(1/ε))` as `ε → 0`
(`eq:OptimalExponentFF_length`), and `γ*(K) = ∞` (`eq:OptimalExponentFF`).

`H` is the real far-field space `H_∞^ℝ` (`def:RealFarFieldSpace`); by
`lem:RealFarFieldSpace` compactness and the code length are the same in `H_∞`.  The hypotheses
are `cor:EllipsoidEntropy` (`hEntropy`, compactness and the upper bound in
`eq:EllipsoidEntropy`), `cor:FFSingularValuesGeometric` for `q = 1/2` (`hGeom`) and
`lem:FarFieldRealEllipsoid` (`hEll`). -/
theorem optimalExponentFF [CompleteSpace H] (K : Set H) (σTE σTM : ℕ → ℝ)
    -- `cor:EllipsoidEntropy`: compactness and the upper bound of `eq:EllipsoidEntropy`
    (hEntropy : ∀ (e : ℕ → H) (σ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes σ →
      IsCompact (ellipsoid e σ) ∧ ∀ ε : ℝ, 0 < ε → ε < σ 0 →
        ∃ N : ℕ, coveringNumber ε (ellipsoid e σ) = N ∧
          Real.logb 2 N ≤ (countingFn σ (ε / 4) : ℝ) *
            Real.logb 2 (4 * √(countingFn σ (ε / 4) : ℝ) * σ 0 / ε + 1))
    -- `cor:FFSingularValuesGeometric` (`eq:FFSVGeometric`) with `q = 1/2`
    (hGeom : ∃ C : ℝ, 0 < C ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → σTE ℓ ≤ C * (1 / 2) ^ ℓ ∧ σTM ℓ ≤ C * (1 / 2) ^ ℓ)
    -- `lem:FarFieldRealEllipsoid`
    (hEll : ∃ (e : ℕ → H) (τ : ℕ → ℝ) (deg : ℕ → ℕ), Orthonormal ℝ e ∧ IsSemiAxes τ ∧
      K = ellipsoid e τ ∧ (∀ i, 1 ≤ deg i ∧ (τ i = σTE (deg i) ∨ τ i = σTM (deg i))) ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → Set.ncard {i | deg i = ℓ} = 4 * (2 * ℓ + 1)) :
    IsCompact K ∧
    (∃ M > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n : ℕ, codeLength ε K = n ∧ (n : ℝ) ≤ M * Real.logb 2 (1 / ε) ^ 3) ∧
    optExp K = ⊤ := by
  obtain ⟨e, τ, deg, he, hτ, rfl, hdeg, hcard⟩ := hEll
  obtain ⟨C, hC, hσ⟩ := hGeom
  have hEnt := hEntropy e τ he hτ
  -- Step "Compactness": `cor:EllipsoidEntropy`; the set contains `0`.
  have hne : (ellipsoid e τ).Nonempty := ⟨0, FFExponent.zero_mem_ellipsoid e τ⟩
  -- Step "Counting": the bound `eq:FFSemiAxisBound`.
  have hτC : ∀ i, τ i ≤ C * (1 / 2) ^ deg i := fun i => by
    rcases (hdeg i).2 with h | h <;> rw [h]
    · exact (hσ _ (hdeg i).1).1
    · exact (hσ _ (hdeg i).1).2
  have hτ0 : τ 0 ≤ C / 2 := by
    have h1 : ((1 : ℝ) / 2) ^ deg 0 ≤ (1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hdeg 0).1
    calc τ 0 ≤ C * (1 / 2) ^ deg 0 := hτC 0
      _ ≤ C * (1 / 2) ^ 1 := by gcongr
      _ = C / 2 := by ring
  have hτpos : 0 < τ 0 := hτ.2.1 0
  -- Step "Code Length": the bound `eq:FFCodeLengthBound`.
  have hbound : ∀ ε : ℝ, 0 < ε → ε < τ 0 → ∃ n : ℕ, codeLength ε (ellipsoid e τ) = n ∧
      (n : ℝ) ≤ 1 + 8 * (Real.logb 2 (4 * C / ε) + 1) ^ 3 := by
    intro ε hε hετ
    set lam := Real.logb 2 (4 * C / ε) with hlamdef
    -- `eq:FFLambda`: `2^λ = 4C/ε` and `λ > 3`.
    have h2lam : (2 : ℝ) ^ lam = 4 * C / ε := Real.rpow_logb two_pos (by norm_num) (by positivity)
    have hlam3 : 3 < lam := by
      rw [hlamdef, Real.lt_logb_iff_rpow_lt one_lt_two (by positivity),
        show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, lt_div_iff₀ hε]
      linarith
    have hlam0 : 0 ≤ lam := by linarith
    -- `eq:FFCountBound`.
    have hn := FFExponent.countBound hC hε (fun i => (hdeg i).1) hcard hτC hlam0
    -- `eq:CodeLengthCovering` and `eq:EllipsoidEntropy`.
    obtain ⟨N, hN, hlog⟩ := hEnt.2 ε hε hετ
    obtain ⟨n, -, hn', -, -, hup⟩ := codeLengthCovering_of_coveringNumber_eq hne hN
    refine ⟨n, hn', hup.trans ?_⟩
    set m := (countingFn τ (ε / 4) : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hsq : √m ≤ 2 * (lam + 1) := by
      calc √m ≤ √((2 * (lam + 1)) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * (lam + 1) := Real.sqrt_sq (by linarith)
    have harg : 4 * √m * τ 0 / ε ≤ (lam + 1) * (2 : ℝ) ^ lam := by
      rw [h2lam]
      calc 4 * √m * τ 0 / ε ≤ 4 * (2 * (lam + 1)) * (C / 2) / ε := by gcongr
        _ = (lam + 1) * (4 * C / ε) := by ring
    have harg0 : 0 ≤ 4 * √m * τ 0 / ε := by positivity
    have hlog0 : 0 ≤ Real.logb 2 (4 * √m * τ 0 / ε + 1) :=
      Real.logb_nonneg one_lt_two (by linarith)
    have hlogle : Real.logb 2 (4 * √m * τ 0 / ε + 1) ≤
        Real.logb 2 ((lam + 1) * (2 : ℝ) ^ lam + 1) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    calc 1 + Real.logb 2 (N : ℝ) ≤ 1 + m * Real.logb 2 (4 * √m * τ 0 / ε + 1) := by linarith
      _ ≤ 1 + 4 * (lam + 1) ^ 2 * Real.logb 2 ((lam + 1) * (2 : ℝ) ^ lam + 1) := by
          gcongr ?_ + ?_
          · exact le_rfl
          · exact mul_le_mul hn hlogle hlog0 (by positivity)
      _ ≤ 1 + 4 * (lam + 1) ^ 2 * (2 * (lam + 1)) := by
          gcongr
          exact FFExponent.bitsPerDirection hlam0
      _ = 1 + 8 * (lam + 1) ^ 3 := by ring
  -- Step "Growth of the Bound": `eq:FFCodeLengthLog` for `ε < ε₀ = min {τ_1, 1/2, 1/(8C)}`.
  set ε₀ := min (τ 0) (min (1 / 2) (1 / (8 * C))) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hτpos (lt_min (by norm_num) (by positivity))
  have hgrowth : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ n : ℕ, codeLength ε (ellipsoid e τ) = n ∧
      (n : ℝ) ≤ 65 * Real.logb 2 (1 / ε) ^ 3 ∧ 1 ≤ Real.logb 2 (1 / ε) := by
    intro ε hε hεε
    have h1 : ε < τ 0 := lt_of_lt_of_le hεε (min_le_left _ _)
    have h2 : ε < 1 / 2 := lt_of_lt_of_le hεε ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ε < 1 / (8 * C) := lt_of_lt_of_le hεε ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨n, hn, hnb⟩ := hbound ε hε h1
    set t := Real.logb 2 (1 / ε) with htdef
    have ht1 : 1 ≤ t := by
      have : (2 : ℝ) ^ (1 : ℝ) < 1 / ε := by
        rw [Real.rpow_one, lt_div_iff₀ hε]; linarith
      exact ((Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)).mpr this).le
    -- `eq:FFLambdaLog`: `λ + 1 ≤ 2 log(1/ε)`.
    have h8 : 8 * C * ε < 1 := by
      rw [lt_div_iff₀ (by positivity)] at h3; linarith
    have hlam0 : 0 ≤ Real.logb 2 (4 * C / ε) + 1 := by
      have : 1 ≤ 4 * C / ε := by rw [le_div_iff₀ hε]; linarith
      linarith [Real.logb_nonneg one_lt_two this]
    have hlam : Real.logb 2 (4 * C / ε) + 1 ≤ 2 * t := by
      have hle : 4 * C / ε ≤ (1 / ε) ^ 2 / 2 := by
        rw [div_le_div_iff₀ hε (by norm_num)]
        field_simp
        nlinarith
      calc Real.logb 2 (4 * C / ε) + 1 ≤ Real.logb 2 ((1 / ε) ^ 2 / 2) + 1 := by
            linarith [Real.logb_le_logb_of_le one_lt_two (by positivity) hle]
        _ = 2 * t := by
            rw [Real.logb_div (by positivity) two_ne_zero, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]
            push_cast; ring
    refine ⟨n, hn, ?_, ht1⟩
    have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
    calc (n : ℝ) ≤ 1 + 8 * (Real.logb 2 (4 * C / ε) + 1) ^ 3 := hnb
      _ ≤ 1 + 8 * (2 * t) ^ 3 := by gcongr
      _ = 1 + 64 * t ^ 3 := by ring
      _ ≤ 65 * t ^ 3 := by linarith
  -- Step "Optimal Exponent": `L(ε) ∈ O(ε^{-1/γ})` for every `γ > 0` (`eq:FFExpSqueeze`).
  have hrate : ∀ γ : ℝ, 0 < γ → HasRate (ellipsoid e τ) γ := by
    intro γ hγ
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set T := 24 * γ ^ 4 / Real.log 2 ^ 4 with hTdef
    have hT : 0 < T := by positivity
    have h2T : (0 : ℝ) < (2 : ℝ) ^ T := Real.rpow_pos_of_pos two_pos T
    refine ⟨65, by norm_num, min ε₀ ((2 : ℝ) ^ (-T)),
      lt_min hε₀ (Real.rpow_pos_of_pos two_pos _), fun ε hε hεε => ?_⟩
    obtain ⟨n, hn, hnb, ht1⟩ := hgrowth ε hε (lt_of_lt_of_le hεε (min_le_left _ _))
    refine ⟨n, hn, hnb.trans ?_⟩
    have hεT : ε < ((2 : ℝ) ^ T)⁻¹ := by
      rw [← Real.rpow_neg two_pos.le]; exact lt_of_lt_of_le hεε (min_le_right _ _)
    set t := Real.logb 2 (1 / ε) with htdef
    -- `t = log(1/ε) > T` for small `ε`.
    have htT : T < t := by
      rw [htdef, Real.lt_logb_iff_rpow_lt one_lt_two (by positivity), one_div]
      exact (lt_inv_comm₀ hε h2T).mp hεT
    -- `ε^{-1/γ} = e^{t ln 2/γ}`.
    have hs : ε ^ (-1 / γ) = Real.exp (t * Real.log 2 / γ) := by
      rw [Real.rpow_def_of_pos hε, htdef, Real.logb, one_div, Real.log_inv]
      field_simp
    -- `e^x ≥ x^4/24`.
    have hexp := Real.pow_div_factorial_le_exp (t * Real.log 2 / γ) (by positivity) 4
    have ht0 : 0 ≤ t := by linarith
    rw [hs]
    gcongr
    calc t ^ 3 = t ^ 3 * T / T := by field_simp
      _ ≤ t ^ 3 * t / T := by gcongr
      _ = (t * Real.log 2 / γ) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) := by
          rw [hTdef, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
          field_simp
      _ ≤ Real.exp (t * Real.log 2 / γ) := hexp
  refine ⟨hEnt.1, ⟨65, by norm_num, ε₀, hε₀, fun ε hε hεε => ?_⟩, ?_⟩
  · obtain ⟨n, hn, hnb, -⟩ := hgrowth ε hε hεε
    exact ⟨n, hn, hnb⟩
  -- The supremum in `eq:OptimalExponent` is infinite.
  · apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    have hr : (0 : ℝ) < r + 1 := by positivity
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ optExp (ellipsoid e τ) := le_sSup ⟨r + 1, ⟨hr, hrate _ hr⟩, rfl⟩

end FarField

end Thesis
