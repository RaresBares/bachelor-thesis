/-
Theorem (Optimal Exponent of the TE Near Fields), proofs/17_OptimalExponentNF.tex,
label `thm:OptimalExponentNF`.

Let `R ∈ ℝ` with `R ≥ a`, and let `K^TE_R` be the TE near-field class of `def:NearFieldClasses`.
  (i)  If `R > a`, then `K^TE_R` is compact, `L(ε, K^TE_R) ∈ O(log³(1/ε))` as `ε → 0`, and
       `γ*(K^TE_R) = ∞`                                             (`eq:OptimalExponentNF_out`).
  (ii) If `R = a`, then `K^TE_a` is compact, and for every `η > 0` there exist constants
       `c, C_η > 0` such that
         `c ε^{-4/3} ≤ L(ε, K^TE_a) ≤ C_η ε^{-4/3-η}`               (`eq:OptimalExponentNF_length`)
       for all sufficiently small `ε > 0`.  In particular `γ*(K^TE_a) = 3/4`
                                                                (`eq:OptimalExponentNF_boundary`).

Theorem (Optimal Exponent of the TM Near Fields), same file, label `thm:OptimalExponentNFTM`.

Let `R ∈ ℝ` with `R ≥ a`, and let `K^TM_R` be the TM near-field class of `def:NearFieldClasses`.
  (i)  If `R > a`, then `K^TM_R` is compact, `L(ε, K^TM_R) ∈ O(log³(1/ε))` as `ε → 0`, and
       `γ*(K^TM_R) = ∞`.
  (ii) If `R = a`, then `K^TM_a` is unbounded, and `L(ε, K^TM_a) = ∞` for every `ε > 0`.

The logarithm `log` is to base `2`.  The code length `L` and the optimal exponent `γ*` are those of
`ThesisLean/CodeLength.lean` (`def:CodeLength`), the covering number that of
`ThesisLean/CodeLengthCovering.lean` (`def:CoveringNumber`), and the ellipsoid `eq:ellipsoid`, the
conditions `eq:SemiAxes` and the counting function `eq:counting_function` (`def:Ellipsoid`) those
of `ThesisLean/DecayAndFFExponent.lean` (`ellipsoid`, `IsSemiAxes`, `countingFn`).  An
O-statement is given in the form of `def:asymptotic_notation`: there are `M, ε₀ > 0` with
`L(ε, K)` finite and `L(ε, K) ≤ M log³(1/ε)` for `0 < ε < ε₀`; "for all sufficiently small `ε`"
means "for all `0 < ε < ε₀`" for some `ε₀ > 0`.

Setting.  `H` is a complex Hilbert space (the field space `F = L²(S_R; ℂ³)` on the sphere of the
fixed radius `R`).  The index set `Λ` of `eq:NFClassIndexSet` is `NFTruncationBoundary.Lam`, and
the near-field classes of `def:NearFieldClasses` are `NFTruncationBoundary.nfClass σ u`, the sums
`∑_{(ℓ,m) ∈ Λ} σ_ℓ x_{ℓm} u_{ℓm}` (convergent in `H`) with complex coefficients and
`∑ |x_{ℓm}|² ≤ 1`, where `u : Λ → H` are the left singular vectors and `σ_ℓ = σ^s_ℓ(R)`.
Compactness, covering numbers and code lengths depend only on the norm of `H`; the ellipsoids of
`def:Ellipsoid` have real coefficients, so they are formed in `H` regarded as a real Hilbert space
(`InnerProductSpace.complexToReal`, inner product `Re ⟨·,·⟩`).  As in
`ThesisLean/NFSingularValueBoundsTE.lean` and `ThesisLean/NFSingularValuesTM.lean`, the spherical
Bessel functions are arbitrary functions `j y : ℕ → ℝ → ℝ`, `h_ℓ^(1) = hankel1 j y ℓ`, the
singular values are a function `σ : ℕ → ℝ → ℝ`, `(ℓ, R) ↦ σ^s_ℓ(R)`, the regular multipoles
`M^reg_ℓ`, `N^reg_ℓ` are elements of a normed space `E` (the current densities), and the norms of
the outgoing multipoles are real numbers `Mout ℓ R`, `Nout ℓ R`.

Assumptions (formulas of Olver et al. (DLMF) and results of the thesis without a Lean proof):
* `hsum`: Olver et al. (10.49.17), (10.49.18),
  `j_ℓ(x)² + y_ℓ(x)² = ∑_{m=0}^ℓ s_m(ℓ+1/2) / x^(2m+2)` for `x > 0` (hypothesis of
  `prop:NFSVBoundTE`, `prop:NFSVLowerTE`, `prop:NFSVBoundTM`, `lem:NFSingularValuesPositive` and
  `cor:NFSingularValuesAsymptotic`);
* TM only: `hrecH`, `hrec`: the recurrence `eq:xf_derivative` (Olver et al. (10.51.2)) for `h^(1)`
  and for `j` (hypotheses of `prop:NFSVBoundTM` and `cor:NFSingularValuesAsymptotic`); `hser`:
  Olver et al. (10.53.1) (hypothesis of `cor:NFSingularValuesAsymptotic`);
* `hσ`: `eq:NF_sv_product` of `thm:NFSingularValues` for `R ≥ a` (`eq:NFSVProduct` of
  `rem:NFSVFormulas`), `σ^TE_ℓ(R) = k² Z ‖M^reg_ℓ‖ ‖M^out_ℓ‖`, `σ^TM_ℓ(R) = k² Z ‖N^reg_ℓ‖ ‖N^out_ℓ‖`;
* `hMreg_ne`, `hNreg_ne`: the regular multipoles are nonzero (`thm:NFSingularValues`);
* `hMout_nonneg`, `hMout`, `hNout_nonneg`, `hNout`: `eq:norm_M_out`, `eq:norm_N_out` of
  `lem:MultipoleNorms` (for `R = a` the convention of the notation of the section);
* `hMreg_upper`, `hMreg_lower`, `hNreg_upper`: `eq:MregNormBound`, `eq:MregNormLower`,
  `eq:NregNormBound` of `prop:FFSingularValueBounds`;
* TM only: `hTMa`: `eq:NF_sv_TM` at `R = a` (`def:NFSingularValuesBoundary`), the explicit form
  that `cor:NFSingularValuesAsymptotic` needs;
* TM only: `hu`: the left singular vectors on `S_a` are normalized, `‖u_{ℓm}‖ = 1` (notation of
  the section: the normalized outgoing multipoles `eq:NF_vectors_TM`);
* `hEntropy`: `cor:EllipsoidEntropy`: every ellipsoid in the real Hilbert space `H` is compact,
  and for `0 < ε < σ₁` the covering number is finite and satisfies both bounds of
  `eq:EllipsoidEntropy` (`NFExponent.EntropyBounds`);
* `hEll`: `rem:NFClassEllipsoid` together with `def:NFClassSemiAxes`: if the semi axes are
  positive and tend to zero, then `K^s_R` is an ellipsoid in the sense of `eq:ellipsoid` whose
  semi axes are the singular values `σ_ℓ`, listed in nonincreasing order.  Since the coefficients
  `x_{ℓm}` of `def:NearFieldClasses` are complex and those of `eq:ellipsoid` are real, every
  pair `(ℓ, m)` contributes the two real directions `u_{ℓm}` and `i u_{ℓm}` with the semi axis
  `σ_ℓ`: the hypothesis is an enumeration `π : ℕ ≃ Λ × Bool` (`false` for `u_{ℓm}`, `true` for
  `i u_{ℓm}`) with `K^s_R = ellipsoid e τ`, `τ_n = σ_{ℓ(π n)}` nonincreasing and `e` orthonormal.
  This is the open question noted in the documentation of the tex file (line 38): the remark as
  printed counts every semi axis once (`2ℓ+1` per degree); in real terms it appears twice
  (`2(2ℓ+1)` per degree).  The counting function of the ellipsoid is therefore twice the count
  of the pairs `(ℓ, m)`, which changes only constants of the proof.
The results `lem:NFSingularValuesPositive`, `lem:NFClassDegreeSum`, `prop:NFSVBoundTE`,
`prop:NFSVLowerTE`, `prop:NFSVBoundTM`, `cor:NFSingularValuesAsymptotic` and
`cor:CodeLengthCovering` are used in their Lean forms.  Everything else (the decay of the semi
axes, the bounds `eq:NFCodeLengthUpper`, `eq:NFCodeLengthLower`, `eq:NFClassGeometric`,
`eq:NFClassCountOut`, `eq:NFClassLengthOut`, `eq:NFBoundaryPowers`, `eq:NF_boundary_twosided`,
`eq:NFBoundaryCount`, `eq:NFBoundaryExpLinear`, `eq:NFBoundaryLengthUpperTE`,
`eq:NFBoundaryLengthLowerTE`, `eq:NFClassGeometricTM`, the optimal exponents and the
unboundedness for TM on `S_a`) is proved.  The value `L = ∞` in (ii) of the TM theorem is `⊤` in
`ℕ∞`; the optimal exponent `3/4` is `ENNReal.ofReal (3/4)` in `[0, ∞]`.
-/
import ThesisLean.DecayAndFFExponent
import ThesisLean.NFSingularValueBoundsTE
import ThesisLean.NFTruncationBoundary

open Nat Filter Topology Set
open scoped ENNReal

namespace Thesis

open NFTruncationBoundary

namespace NFExponent

/-! ### Ellipsoids and counting functions -/

section Ellipsoid

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two bounds of `eq:EllipsoidEntropy` (`cor:EllipsoidEntropy`): for `0 < ε < σ₁` the
covering number `N(ε; E)` is finite and
`∑_{n ≤ n(ε)} log(σ_n/ε) ≤ log N(ε; E) ≤ n(ε/4) log(4 √n(ε/4) σ₁/ε + 1)`.
The index `n ∈ ℕ = {1, 2, …}` of the thesis is `n - 1` in Lean, so `σ₁` is `τ 0`. -/
def EntropyBounds (e : ℕ → H) (τ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < τ 0 → ∃ N : ℕ, coveringNumber ε (ellipsoid e τ) = N ∧
    ∑ n ∈ Finset.range (countingFn τ ε), Real.logb 2 (τ n / ε) ≤ Real.logb 2 N ∧
    Real.logb 2 N ≤ (countingFn τ (ε / 4) : ℝ) *
      Real.logb 2 (4 * √(countingFn τ (ε / 4) : ℝ) * τ 0 / ε + 1)

/-- The semi axes larger than `δ > 0` are the first `n(δ)` ones (`rem:EllipsoidWellDefined`). -/
theorem setOf_lt_eq_Iio {τ : ℕ → ℝ} (hτ : IsSemiAxes τ) {δ : ℝ} (hδ : 0 < δ) :
    {n | δ < τ n} = Iio (countingFn τ δ) := by
  have hex : ∃ N, τ N ≤ δ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hτ.2.2.eventually (gt_mem_nhds hδ))
    exact ⟨N, (hN N le_rfl).le⟩
  classical
  have hS : {n | δ < τ n} = Iio (Nat.find hex) := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_Iio]
    constructor
    · intro h
      by_contra hn
      exact absurd ((hτ.1 (not_lt.mp hn)).trans (Nat.find_spec hex)) (not_le.mpr h)
    · intro h
      exact not_le.mp (Nat.find_min hex h)
  have hc : countingFn τ δ = Nat.find hex := by
    rw [countingFn, hS, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  rw [hc, hS]

/-- The counting function is at most `n(δ) ≤ n(δ')` for `δ' ≤ δ`. -/
theorem countingFn_anti {τ : ℕ → ℝ} (hτ : IsSemiAxes τ) {δ δ' : ℝ} (hδ' : 0 < δ')
    (h : δ' ≤ δ) : countingFn τ δ ≤ countingFn τ δ' := by
  have hδ : 0 < δ := hδ'.trans_le h
  by_contra hc
  have h1 : δ < τ (countingFn τ δ') := by
    have hmem : countingFn τ δ' ∈ {n | δ < τ n} := by
      rw [setOf_lt_eq_Iio hτ hδ]; exact not_le.mp hc
    exact hmem
  have h2 : countingFn τ δ' ∈ {n | δ' < τ n} := show δ' < τ _ from h.trans_lt h1
  rw [setOf_lt_eq_Iio hτ hδ'] at h2
  exact lt_irrefl _ (Set.mem_Iio.mp h2)

/-- Step "Code Length of an Ellipsoid", `eq:NFCodeLengthUpper`: for `0 < ε < σ₁`,
`L(ε, E) ≤ 1 + log N(ε; E) ≤ 1 + n(ε/4) log(4 √n(ε/4) σ₁/ε + 1)` (`cor:CodeLengthCovering` and
`cor:EllipsoidEntropy`). -/
theorem codeLength_upper {e : ℕ → H} {τ : ℕ → ℝ} (hEnt : EntropyBounds e τ) {ε : ℝ}
    (hε : 0 < ε) (hετ : ε < τ 0) :
    ∃ n : ℕ, codeLength ε (ellipsoid e τ) = n ∧
      (n : ℝ) ≤ 1 + (countingFn τ (ε / 4) : ℝ) *
        Real.logb 2 (4 * √(countingFn τ (ε / 4) : ℝ) * τ 0 / ε + 1) := by
  obtain ⟨N, hN, -, hlog⟩ := hEnt ε hε hετ
  obtain ⟨n, -, hn, -, -, hup⟩ :=
    codeLengthCovering_of_coveringNumber_eq ⟨0, FFExponent.zero_mem_ellipsoid e τ⟩ hN
  exact ⟨n, hn, by linarith⟩

/-- Step "Code Length of an Ellipsoid", `eq:NFCodeLengthLower`: for `0 < 2ε < σ₁`,
`L(ε, E) ≥ log N(2ε; E) ≥ ∑_{σ_n > 2ε} log(σ_n/(2ε)) ≥ n(4ε)`. -/
theorem count_le_codeLength {e : ℕ → H} {τ : ℕ → ℝ} (hτ : IsSemiAxes τ)
    (hEnt : EntropyBounds e τ) {ε : ℝ} (hε : 0 < ε) (h2ε : 2 * ε < τ 0) {n : ℕ}
    (hn : codeLength ε (ellipsoid e τ) = n) : (countingFn τ (4 * ε) : ℝ) ≤ n := by
  obtain ⟨N₂, hN₂, hlow, -⟩ := hEnt (2 * ε) (by positivity) h2ε
  obtain ⟨N, hN, -⟩ := hEnt ε hε (by linarith)
  obtain ⟨ℓ, K₂, hℓ, hK₂, hlog, -⟩ :=
    codeLengthCovering_of_coveringNumber_eq ⟨0, FFExponent.zero_mem_ellipsoid e τ⟩ hN
  have hK : K₂ = N₂ := by rw [hK₂] at hN₂; exact_mod_cast hN₂
  have hℓn : ℓ = n := by rw [hℓ] at hn; exact_mod_cast hn
  have h2 : (0 : ℝ) < 2 * ε := by positivity
  have hsub : countingFn τ (4 * ε) ≤ countingFn τ (2 * ε) :=
    countingFn_anti hτ h2 (by linarith)
  -- Every term is positive, and every term with `σ_n > 4ε` is at least `log 2 = 1`.
  calc (countingFn τ (4 * ε) : ℝ) = ∑ i ∈ Finset.range (countingFn τ (4 * ε)), (1 : ℝ) := by
        simp
    _ ≤ ∑ i ∈ Finset.range (countingFn τ (4 * ε)), Real.logb 2 (τ i / (2 * ε)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ∈ {n | 4 * ε < τ n} := by
          rw [setOf_lt_eq_Iio hτ (by positivity)]; exact Finset.mem_range.mp hi
        have hi'' : 4 * ε < τ i := hi'
        rw [Real.le_logb_iff_rpow_le one_lt_two (div_pos (by linarith) h2),
          Real.rpow_one, le_div_iff₀ h2]
        linarith
    _ ≤ ∑ i ∈ Finset.range (countingFn τ (2 * ε)), Real.logb 2 (τ i / (2 * ε)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub)
          fun i hi _ => ?_
        have hi' : i ∈ {n | 2 * ε < τ n} := by
          rw [setOf_lt_eq_Iio hτ h2]; exact Finset.mem_range.mp hi
        have hi'' : 2 * ε < τ i := hi'
        exact Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ h2]; linarith)
    _ ≤ Real.logb 2 (N₂ : ℝ) := hlow
    _ ≤ ℓ := by rw [← hK]; exact hlog
    _ = n := by exact_mod_cast hℓn

end Ellipsoid

/-! ### Counting the semi axes by degree (`lem:NFClassDegreeSum`) -/

/-- Upper bound on the count: if every pair `(ℓ, m)` with `σ_ℓ > δ` has degree `ℓ ≤ P`, then
`n(δ) ≤ 2 P (P+2)`, since each of the `P (P+2)` pairs of degree at most `P`
(`lem:NFClassDegreeSum`) contributes two real semi axes. -/
theorem count_le {τ σ : ℕ → ℝ} (π : ℕ ≃ Lam × Bool) (hτσ : ∀ n, τ n = σ (π n).1.1.1) {δ : ℝ}
    (P : ℕ) (h : ∀ p : Lam, δ < σ p.1.1 → p.1.1 ≤ P) :
    countingFn τ δ ≤ 2 * (P * (P + 2)) := by
  classical
  unfold countingFn
  have hle : {n | δ < τ n}.ncard ≤
      (↑(degreePairs P ×ˢ (Finset.univ : Finset Bool)) : Set ((Σ _ : ℕ, ℤ) × Bool)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun n => ((π n).1.1, (π n).2)) ?_ ?_
      (Finset.finite_toSet _)
    · intro n hn
      have hn' : δ < σ (π n).1.1.1 := by rw [← hτσ]; exact hn
      have hmem := (mem_degreePairs P (π n).1.1.1 (π n).1.1.2).mpr
        ⟨⟨(π n).1.2.1, h (π n).1 hn'⟩, (π n).1.2.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨by simpa using hmem, Finset.mem_univ _⟩)
    · intro n₁ _ n₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact π.injective (Prod.ext (Subtype.ext heq.1) heq.2)
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    (degreeSum P).1, (degreeSum P).2.1, (degreeSum P).2.2] at hle
  linarith

/-- The index `π⁻¹(s, b) ∈ ℕ` of a pair `s = (ℓ, m) ∈ Λ` with the flag `b` (and `0` if
`s ∉ Λ`). -/
noncomputable def pairIndex (π : ℕ ≃ Lam × Bool) (x : (Σ _ : ℕ, ℤ) × Bool) : ℕ :=
  if hx : 1 ≤ x.1.1 ∧ |x.1.2| ≤ x.1.1 then π.symm ((Subtype.mk x.1 hx : Lam), x.2) else 0

theorem pairIndex_of (π : ℕ ≃ Lam × Bool) {ℓ : ℕ} {m : ℤ} (b : Bool)
    (hx : 1 ≤ ℓ ∧ |m| ≤ (ℓ : ℤ)) :
    pairIndex π (⟨ℓ, m⟩, b) = π.symm ((Subtype.mk ⟨ℓ, m⟩ hx : Lam), b) :=
  dite_eq_left hx

/-- Lower bound on the count: if `σ_ℓ > δ` for every degree `1 ≤ ℓ ≤ P`, then
`n(δ) ≥ 2 P (P+2)` (`lem:NFClassDegreeSum`, two real semi axes per pair). -/
theorem le_count {τ σ : ℕ → ℝ} (π : ℕ ≃ Lam × Bool) (hτσ : ∀ n, τ n = σ (π n).1.1.1)
    (hτ : IsSemiAxes τ) {δ : ℝ} (hδ : 0 < δ) (P : ℕ) (h : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P → δ < σ ℓ) :
    2 * (P * (P + 2)) ≤ countingFn τ δ := by
  classical
  have hfin : {n | δ < τ n}.Finite := by rw [setOf_lt_eq_Iio hτ hδ]; exact Set.finite_Iio _
  unfold countingFn
  have hle : (↑(degreePairs P ×ˢ (Finset.univ : Finset Bool)) :
      Set ((Σ _ : ℕ, ℤ) × Bool)).ncard ≤ {n | δ < τ n}.ncard := by
    refine Set.ncard_le_ncard_of_injOn (pairIndex π) ?_ ?_ hfin
    · rintro ⟨⟨ℓ, m⟩, b⟩ hx
      have hx' : (⟨ℓ, m⟩ : Σ _ : ℕ, ℤ) ∈ degreePairs P :=
        (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_degreePairs P ℓ m).mp hx'
      show δ < τ (pairIndex π (⟨ℓ, m⟩, b))
      rw [pairIndex_of π b ⟨h1, h3⟩, hτσ, Equiv.apply_symm_apply]
      exact h ℓ h1 h2
    · rintro ⟨⟨ℓ₁, m₁⟩, b₁⟩ hx₁ ⟨⟨ℓ₂, m₂⟩, b₂⟩ hx₂ heq
      have hx₁' : (⟨ℓ₁, m₁⟩ : Σ _ : ℕ, ℤ) ∈ degreePairs P :=
        (Finset.mem_product.mp (Finset.mem_coe.mp hx₁)).1
      have hx₂' : (⟨ℓ₂, m₂⟩ : Σ _ : ℕ, ℤ) ∈ degreePairs P :=
        (Finset.mem_product.mp (Finset.mem_coe.mp hx₂)).1
      obtain ⟨⟨h11, -⟩, h13⟩ := (mem_degreePairs P ℓ₁ m₁).mp hx₁'
      obtain ⟨⟨h21, -⟩, h23⟩ := (mem_degreePairs P ℓ₂ m₂).mp hx₂'
      rw [pairIndex_of π b₁ ⟨h11, h13⟩, pairIndex_of π b₂ ⟨h21, h23⟩] at heq
      obtain ⟨e1, e2⟩ := Prod.ext_iff.mp (π.symm.injective heq)
      exact Prod.ext (Subtype.ext_iff.mp e1) e2
  rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    (degreeSum P).1, (degreeSum P).2.1, (degreeSum P).2.2] at hle
  linarith

/-! ### Optimal exponents from bounds on the code length -/

section Exponent

variable {H : Type*} [SeminormedAddCommGroup H]

/-- If `L(ε, K) ≤ M log³(1/ε)` for small `ε`, then `L(ε, K) ∈ O(ε^{-1/γ})` for every `γ > 0`,
because `ε^{1/γ} log³(1/ε) → 0`; hence `γ*(K) = ∞` (last step of Case 1). -/
theorem optExp_eq_top_of_logCube {K : Set H} {M ε₀ : ℝ} (hM : 0 < M) (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n : ℕ, codeLength ε K = n ∧ (n : ℝ) ≤ M * Real.logb 2 (1 / ε) ^ 3) :
    optExp K = ⊤ := by
  have hrate : ∀ γ : ℝ, 0 < γ → HasRate K γ := by
    intro γ hγ
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    set T := 24 * γ ^ 4 / Real.log 2 ^ 4 with hTdef
    have hT : 0 < T := by positivity
    have h2T : (0 : ℝ) < (2 : ℝ) ^ T := Real.rpow_pos_of_pos two_pos T
    refine ⟨M, hM, min ε₀ ((2 : ℝ) ^ (-T)),
      lt_min hε₀ (Real.rpow_pos_of_pos two_pos _), fun ε hε hεε => ?_⟩
    obtain ⟨n, hn, hnb⟩ := h ε hε (lt_of_lt_of_le hεε (min_le_left _ _))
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
    -- `e^x ≥ x^4/24`, so `t³ ≤ e^{t ln 2/γ}` for `t ≥ T`.
    have ht0 : 0 ≤ t := by linarith
    have hexp := Real.pow_div_factorial_le_exp (t * Real.log 2 / γ)
      (div_nonneg (mul_nonneg ht0 hl2.le) hγ.le) 4
    rw [hs]
    gcongr
    calc t ^ 3 = t ^ 3 * T / T := by field_simp
      _ ≤ t ^ 3 * t / T := by gcongr
      _ = (t * Real.log 2 / γ) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) := by
          rw [hTdef, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
          field_simp
      _ ≤ Real.exp (t * Real.log 2 / γ) := hexp
  -- The supremum in `eq:OptimalExponent` is infinite.
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  have hr : (0 : ℝ) < r + 1 := by positivity
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ optExp K := le_sSup ⟨r + 1, ⟨hr, hrate _ hr⟩, rfl⟩

/-- Step "Optimal Exponent" of Case 2: the bounds `eq:NFBoundaryLengthBoth` for every `η > 0`
give `L(ε, K) ∈ O(ε^{-(4/3+η)})` and `L(ε, K) ∉ O(ε^{-(4/3-η)})`, hence `γ*(K) = 3/4`. -/
theorem optExp_eq_three_quarters {K : Set H}
    (h : ∀ η : ℝ, 0 < η → ∃ c > 0, ∃ Cη > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n : ℕ, codeLength ε K = n ∧ c * ε ^ (-(4 / 3 : ℝ)) ≤ n ∧
        (n : ℝ) ≤ Cη * ε ^ (-(4 / 3 : ℝ) - η)) :
    optExp K = ENNReal.ofReal (3 / 4) := by
  -- Every `γ ∈ (0, 3/4)` is admissible: take `η = 1/γ - 4/3`.
  have hrate : ∀ γ : ℝ, 0 < γ → γ < 3 / 4 → HasRate K γ := by
    intro γ hγ hγ34
    have hη : 0 < 1 / γ - 4 / 3 := by
      rw [sub_pos, lt_div_iff₀ hγ]; linarith
    obtain ⟨c, -, Cη, hCη, ε₀, hε₀, hb⟩ := h (1 / γ - 4 / 3) hη
    refine ⟨Cη, hCη, ε₀, hε₀, fun ε hε hεε => ?_⟩
    obtain ⟨n, hn, -, hup⟩ := hb ε hε hεε
    refine ⟨n, hn, hup.trans (le_of_eq ?_)⟩
    congr 2
    ring
  -- No `γ > 3/4` is admissible, by the lower bound.
  have hno : ∀ γ : ℝ, 0 < γ → HasRate K γ → γ ≤ 3 / 4 := by
    intro γ hγ hr
    by_contra hγ34'
    have hγ34 : 3 / 4 < γ := not_le.mp hγ34'
    obtain ⟨K', hK', ε₁, hε₁, hb₁⟩ := hr
    obtain ⟨c, hc, Cη, -, ε₀, hε₀, hb⟩ := h 1 one_pos
    set β := 4 / 3 - 1 / γ with hβ
    have hβ0 : 0 < β := by
      rw [hβ, sub_pos, div_lt_iff₀ hγ]; linarith
    set x := c / (2 * K') with hx
    have hx0 : 0 < x := by positivity
    set ε := min (min ε₀ ε₁ / 2) (x ^ (1 / β)) with hεdef
    have hε : 0 < ε := lt_min (by positivity) (Real.rpow_pos_of_pos hx0 _)
    have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _)
      (by linarith [min_le_left ε₀ ε₁, lt_min hε₀ hε₁])
    have hεε₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _)
      (by linarith [min_le_right ε₀ ε₁, lt_min hε₀ hε₁])
    obtain ⟨n, hn, hlow, -⟩ := hb ε hε hεε₀
    obtain ⟨n', hn', hup⟩ := hb₁ ε hε hεε₁
    have hnn : n = n' := by rw [hn] at hn'; exact_mod_cast hn'
    subst hnn
    -- `ε^β ≤ x = c/(2K')`.
    have hεβ : ε ^ β ≤ x := by
      calc ε ^ β ≤ (x ^ (1 / β)) ^ β := Real.rpow_le_rpow hε.le (min_le_right _ _) hβ0.le
        _ = x := by rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
    -- `c ε^{-4/3} ≤ K' ε^{-1/γ} = K' ε^β ε^{-4/3}`.
    have hsplit : ε ^ (-1 / γ) = ε ^ β * ε ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add hε]; congr 1; rw [hβ]; ring
    have hpos : 0 < ε ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hε _
    have h1 : c * ε ^ (-(4 / 3 : ℝ)) ≤ K' * ε ^ β * ε ^ (-(4 / 3 : ℝ)) := by
      calc c * ε ^ (-(4 / 3 : ℝ)) ≤ n := hlow
        _ ≤ K' * ε ^ (-1 / γ) := hup
        _ = K' * ε ^ β * ε ^ (-(4 / 3 : ℝ)) := by rw [hsplit]; ring
    have h2 : c ≤ K' * ε ^ β := le_of_mul_le_mul_right h1 hpos
    have h3 : K' * ε ^ β ≤ K' * x := mul_le_mul_of_nonneg_left hεβ hK'.le
    have h4 : K' * x = c / 2 := by
      rw [hx, mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
    linarith
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨γ, ⟨hγ, hr⟩, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hno γ hγ hr)
  · refine le_of_forall_lt fun b hb => ?_
    have hbtop : b ≠ ⊤ := ne_top_of_lt hb
    have hb' : b.toReal < 3 / 4 := by
      rwa [← ENNReal.ofReal_toReal hbtop, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hb
    set γ := (b.toReal + 3 / 4) / 2 with hγ
    have hγ0 : 0 < γ := by have := ENNReal.toReal_nonneg (a := b); rw [hγ]; linarith
    have hbγ : b < ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_toReal hbtop, ENNReal.ofReal_lt_ofReal_iff hγ0]; rw [hγ]; linarith
    exact lt_of_lt_of_le hbγ (le_sSup ⟨γ, ⟨hγ0, hrate γ hγ0 (by rw [hγ]; linarith)⟩, rfl⟩)

end Exponent

/-! ### The two cases for an ellipsoid with semi axes indexed by degree -/

section Cases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Case 1 of the proof of `thm:OptimalExponentNF`: if `σ_ℓ ≤ C q^ℓ` (`eq:NFClassGeometric`),
then `n(δ) ≤ 2 (p_δ + 1)²` with `p_δ = log(C/δ)/log(1/q)` (`eq:NFClassCountOut`), and
`L(ε, E) ≤ M log³(1/ε)` for small `ε` (`eq:NFClassLengthOut`). -/
theorem logCube_of_geometric {e : ℕ → H} {τ σ : ℕ → ℝ} (π : ℕ ≃ Lam × Bool)
    (hτσ : ∀ n, τ n = σ (π n).1.1.1) (hτ : IsSemiAxes τ) (hEnt : EntropyBounds e τ)
    {C q : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1) (hσC : ∀ ℓ, 1 ≤ ℓ → σ ℓ ≤ C * q ^ ℓ) :
    ∃ M > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n : ℕ, codeLength ε (ellipsoid e τ) = n ∧ (n : ℝ) ≤ M * Real.logb 2 (1 / ε) ^ 3 := by
  have hτ0 : 0 < τ 0 := hτ.2.1 0
  have hτC : τ 0 < C := by
    have h1 : 1 ≤ (π 0).1.1.1 := (π 0).1.2.1
    calc τ 0 = σ (π 0).1.1.1 := hτσ 0
      _ ≤ C * q ^ (π 0).1.1.1 := hσC _ h1
      _ ≤ C * q ^ 1 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1.le h1) hC.le
      _ < C := by rw [pow_one]; exact mul_lt_of_lt_one_right hC hq1
  -- Constants.
  set L₁ := Real.log (1 / q) with hL₁
  have hL₁pos : 0 < L₁ := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hq0).mpr hq1)
  have hlam0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A := |Real.log (4 * C)| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set B := (A + Real.log 2) / L₁ + 1 with hB
  have hB0 : 0 < B := by
    have := div_nonneg (add_nonneg hA0 hlam0.le) hL₁pos.le
    rw [hB]; linarith
  set D := 4 * √2 * B * τ 0 + 1 with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 4 * √2 * B * τ 0 :=
      mul_nonneg (mul_nonneg (by positivity) hB0.le) hτ0.le
    rw [hD]; linarith
  have hlogD : 0 ≤ Real.logb 2 D := Real.logb_nonneg one_lt_two hD1
  have hM : 0 < 1 + 2 * B ^ 2 * (Real.logb 2 D + 2) := by
    have := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg B))
      (by linarith : (0 : ℝ) ≤ Real.logb 2 D + 2)
    linarith
  have hε0' : ∀ ε : ℝ, 0 < ε → ε ≠ 0 := fun ε h => h.ne'
  refine ⟨1 + 2 * B ^ 2 * (Real.logb 2 D + 2), hM, min (τ 0) (1 / 2),
    lt_min hτ0 (by norm_num), fun ε hε hεε => ?_⟩
  have hεne := hε0' ε hε
  have hετ : ε < τ 0 := lt_of_lt_of_le hεε (min_le_left _ _)
  have hε2 : ε < 1 / 2 := lt_of_lt_of_le hεε (min_le_right _ _)
  obtain ⟨n, hn, hnb⟩ := codeLength_upper hEnt hε hετ
  refine ⟨n, hn, hnb.trans ?_⟩
  set t := Real.logb 2 (1 / ε) with ht
  have ht1 : 1 ≤ t := by
    rw [ht, Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one,
      le_div_iff₀ hε]
    linarith
  have hlog1ε : Real.log (1 / ε) = t * Real.log 2 := by
    rw [ht, Real.logb, div_mul_cancel₀ _ hlam0.ne']
  -- Counting (`eq:NFClassCountOut` with `δ = ε/4`).
  have hδ0 : 0 < ε / 4 := by positivity
  have hδC : ε / 4 < C := by linarith
  set p := Real.log (C / (ε / 4)) / L₁ with hp
  have hp0 : 0 ≤ p :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)) hL₁pos.le
  have hdeg : ∀ r : Lam, ε / 4 < σ r.1.1 → r.1.1 ≤ ⌊p⌋₊ := by
    intro r hr
    apply Nat.le_floor
    have h1 := hr.trans_le (hσC _ r.2.1)
    have h2 : Real.log (ε / 4) < Real.log (C * q ^ r.1.1) := Real.log_lt_log hδ0 h1
    rw [Real.log_mul hC.ne' (by positivity), Real.log_pow] at h2
    rw [hp, le_div_iff₀ hL₁pos, Real.log_div hC.ne' hδ0.ne', hL₁, one_div, Real.log_inv]
    linarith
  have hcount : countingFn τ (ε / 4) ≤ 2 * (⌊p⌋₊ * (⌊p⌋₊ + 2)) := count_le π hτσ _ hdeg
  have hP : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le hp0
  have hP0 : (0 : ℝ) ≤ ⌊p⌋₊ := Nat.cast_nonneg _
  set m := (countingFn τ (ε / 4) : ℝ) with hm
  have hmp : m ≤ 2 * (p + 1) ^ 2 := by
    have : m ≤ 2 * ((⌊p⌋₊ : ℝ) * (⌊p⌋₊ + 2)) := by rw [hm]; exact_mod_cast hcount
    linarith [mul_le_mul hP hP hP0 hp0]
  -- `p + 1 ≤ B log(1/ε)`.
  have hpB : p + 1 ≤ B * t := by
    have h1 : Real.log (C / (ε / 4)) = Real.log (4 * C) + t * Real.log 2 := by
      rw [show C / (ε / 4) = (4 * C) * (1 / ε) by rw [div_div_eq_mul_div]; ring,
        Real.log_mul (by positivity) (by positivity), hlog1ε]
    have h2 : Real.log (4 * C) ≤ A * t :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht1)
    have h3 : p ≤ (A + Real.log 2) / L₁ * t := by
      rw [hp, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hL₁pos, h1]
      linarith
    rw [hB]
    linarith
  have hm2 : m ≤ 2 * B ^ 2 * t ^ 2 := by
    calc m ≤ 2 * (p + 1) ^ 2 := hmp
      _ ≤ 2 * (B * t) ^ 2 := by gcongr
      _ = 2 * B ^ 2 * t ^ 2 := by ring
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := by linarith
  have hsq : √m ≤ √2 * B * t := by
    calc √m ≤ √(2 * (B * t) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = √2 * (B * t) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (mul_nonneg hB0.le ht0)]
      _ = √2 * B * t := by ring
  -- The logarithm in `eq:NFCodeLengthUpper` is in `O(log(1/ε))`.
  have htε : t ≤ 1 / ε := FFExponent.logb_two_le_self (by positivity)
  have hinv1 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have harg : 4 * √m * τ 0 / ε + 1 ≤ D * (1 / ε) ^ 2 := by
    have hε1 : 1 ≤ (1 / ε) ^ 2 := one_le_pow₀ hinv1
    calc 4 * √m * τ 0 / ε + 1 ≤ 4 * (√2 * B * t) * τ 0 / ε + 1 := by gcongr
      _ = 4 * √2 * B * τ 0 * (t * (1 / ε)) + 1 := by ring
      _ ≤ 4 * √2 * B * τ 0 * ((1 / ε) * (1 / ε)) + 1 := by gcongr
      _ ≤ 4 * √2 * B * τ 0 * (1 / ε) ^ 2 + 1 * (1 / ε) ^ 2 := by linarith
      _ = D * (1 / ε) ^ 2 := by rw [hD]; ring
  have hargnn : 0 ≤ 4 * √m * τ 0 / ε :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hτ0.le) hε.le
  have hlog0 : 0 ≤ Real.logb 2 (4 * √m * τ 0 / ε + 1) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hlogarg : Real.logb 2 (4 * √m * τ 0 / ε + 1) ≤ (Real.logb 2 D + 2) * t := by
    have hpos : 0 < 4 * √m * τ 0 / ε + 1 := by linarith
    calc Real.logb 2 (4 * √m * τ 0 / ε + 1) ≤ Real.logb 2 (D * (1 / ε) ^ 2) :=
          Real.logb_le_logb_of_le one_lt_two hpos harg
      _ = Real.logb 2 D + 2 * t := by
          rw [Real.logb_mul (ne_of_gt (by linarith)) (by positivity), Real.logb_pow, ← ht]
          push_cast
          ring
      _ ≤ (Real.logb 2 D + 2) * t := by
          linarith [mul_nonneg hlogD (by linarith : (0 : ℝ) ≤ t - 1)]
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
  calc 1 + m * Real.logb 2 (4 * √m * τ 0 / ε + 1)
      ≤ 1 + 2 * B ^ 2 * t ^ 2 * ((Real.logb 2 D + 2) * t) := by
        gcongr ?_ + ?_
        · exact le_rfl
        · exact mul_le_mul hm2 hlogarg hlog0 (by positivity)
    _ = 1 + 2 * B ^ 2 * (Real.logb 2 D + 2) * t ^ 3 := by ring
    _ ≤ (1 + 2 * B ^ 2 * (Real.logb 2 D + 2)) * t ^ 3 := by linarith

/-- Steps "Lower Bound on the Count", "Upper Bound on the Count" and "Both Bounds on the Count"
of Case 2 (`eq:NFBoundaryCount`): if `c₁ ℓ^{-3/2} ≤ σ_ℓ ≤ c₂ ℓ^{-3/2}` for all `ℓ ≥ 1`
(`eq:NF_boundary_twosided`), then every `0 < δ ≤ c₁ 2^{-3/2}` satisfies
`(1/4) (c₁/δ)^{4/3} ≤ n(δ) ≤ 4 (c₂/δ)^{4/3}`. -/
theorem boundary_count {τ σ : ℕ → ℝ} (π : ℕ ≃ Lam × Bool) (hτσ : ∀ n, τ n = σ (π n).1.1.1)
    (hτ : IsSemiAxes τ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ ℓ : ℕ, 1 ≤ ℓ → c₁ / (ℓ : ℝ) ^ ((3 : ℝ) / 2) ≤ σ ℓ)
    (hup : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ ≤ c₂ / (ℓ : ℝ) ^ ((3 : ℝ) / 2))
    {δ : ℝ} (hδ : 0 < δ) (hδc : δ ≤ c₁ * (2 : ℝ) ^ (-(3 / 2 : ℝ))) :
    1 / 4 * (c₁ / δ) ^ ((4 : ℝ) / 3) ≤ countingFn τ δ ∧
      (countingFn τ δ : ℝ) ≤ 4 * (c₂ / δ) ^ ((4 : ℝ) / 3) := by
  have hc12 : c₁ ≤ c₂ := by
    have h1 := hlow 1 le_rfl
    have h2 := hup 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, div_one] at h1 h2
    linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc12
  -- `c₁/δ ≥ 2^{3/2}`.
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hcd : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ c₁ / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left hδc h2pos.le
    rw [Real.rpow_neg (by norm_num)] at this
    calc (2 : ℝ) ^ ((3 : ℝ) / 2) * δ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) *
          (c₁ * ((2 : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := this
      _ = c₁ := by rw [mul_comm c₁, ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
  -- The thresholds `z = (c₁/δ)^{2/3} ≥ 2` and `y = (c₂/δ)^{2/3} ≥ z` (`eq:NFBoundaryThresholds`).
  set z := (c₁ / δ) ^ ((2 : ℝ) / 3) with hz
  set y := (c₂ / δ) ^ ((2 : ℝ) / 3) with hy
  have hz2 : 2 ≤ z := by
    calc (2 : ℝ) = ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ z := Real.rpow_le_rpow h2pos.le hcd (by norm_num)
  have hzy : z ≤ y :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hc12 hδ.le) (by norm_num)
  have hpow32 : ∀ x : ℝ, 0 ≤ x → (x ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = x := by
    intro x hx
    rw [← Real.rpow_mul hx]; norm_num
  have hpowsq : ∀ x : ℝ, 0 ≤ x → (x ^ ((2 : ℝ) / 3)) ^ 2 = x ^ ((4 : ℝ) / 3) := by
    intro x hx
    rw [← Real.rpow_mul_natCast hx]; norm_num
  have hz32 : z ^ ((3 : ℝ) / 2) = c₁ / δ := hpow32 _ (by positivity)
  have hy32 : y ^ ((3 : ℝ) / 2) = c₂ / δ := hpow32 _ (by positivity)
  constructor
  · -- Lower bound on the count (`eq:NFBoundaryCountLower`), with `p` the largest integer `< z`.
    set P := ⌈z⌉₊ - 1 with hPdef
    have hceil1 : 1 ≤ ⌈z⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
    have hPcast : (P : ℝ) = ⌈z⌉₊ - 1 := by rw [hPdef, Nat.cast_sub hceil1, Nat.cast_one]
    have hPz : (P : ℝ) < z := by
      rw [hPcast]; linarith [Nat.ceil_lt_add_one (show 0 ≤ z by linarith)]
    have hPz' : z / 2 ≤ P := by rw [hPcast]; linarith [Nat.le_ceil z]
    have hcount := le_count π hτσ hτ hδ P fun ℓ h1 h2 => by
      have hl : (0 : ℝ) < ℓ := by exact_mod_cast h1
      have hlz : (ℓ : ℝ) < z := lt_of_le_of_lt (by exact_mod_cast h2) hPz
      have h3 : (ℓ : ℝ) ^ ((3 : ℝ) / 2) < c₁ / δ := by
        rw [← hz32]; exact Real.rpow_lt_rpow hl.le hlz (by norm_num)
      have hlp : 0 < (ℓ : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hl _
      refine lt_of_lt_of_le ?_ (hlow ℓ h1)
      rw [lt_div_iff₀ hlp]
      rw [lt_div_iff₀' hδ] at h3
      linarith
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    calc 1 / 4 * (c₁ / δ) ^ ((4 : ℝ) / 3) = (z / 2) ^ 2 := by
          rw [← hpowsq (c₁ / δ) (by positivity), ← hz]; ring
      _ ≤ (P : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hPz' 2
      _ ≤ ((2 * (P * (P + 2)) : ℕ) : ℝ) := by push_cast; linarith [sq_nonneg (P : ℝ)]
      _ ≤ countingFn τ δ := by exact_mod_cast hcount
  · -- Upper bound on the count (`eq:NFBoundaryCountUpper`), with `⌊y⌋`.
    have hcount := count_le (δ := δ) π hτσ ⌊y⌋₊ fun r hr => by
      apply Nat.le_floor
      by_contra hlt'
      have hlt := not_le.mp hlt'
      have hl : (0 : ℝ) < r.1.1 := by exact_mod_cast r.2.1
      have h3 : c₂ / δ < (r.1.1 : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← hy32]; exact Real.rpow_lt_rpow (by linarith) hlt (by norm_num)
      have h4 : σ r.1.1 ≤ c₂ / (r.1.1 : ℝ) ^ ((3 : ℝ) / 2) := hup _ r.2.1
      have h5 : c₂ / (r.1.1 : ℝ) ^ ((3 : ℝ) / 2) < c₂ / (c₂ / δ) :=
        div_lt_div_of_pos_left hc₂ (by positivity) h3
      rw [div_div_cancel₀ hc₂.ne'] at h5
      linarith
    have hy0 : (0 : ℝ) ≤ ⌊y⌋₊ := Nat.cast_nonneg _
    have hyf : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    calc (countingFn τ δ : ℝ) ≤ ((2 * (⌊y⌋₊ * (⌊y⌋₊ + 2)) : ℕ) : ℝ) := by exact_mod_cast hcount
      _ = 2 * ((⌊y⌋₊ : ℝ) * (⌊y⌋₊ + 2)) := by push_cast; ring
      _ ≤ 2 * (y * (2 * y)) := by gcongr; linarith
      _ = 4 * y ^ 2 := by ring
      _ = 4 * (c₂ / δ) ^ ((4 : ℝ) / 3) := by rw [hy, hpowsq (c₂ / δ) (by positivity)]

/-- `x ≤ 2^x` (`eq:NFBoundaryPowerTwo`, which the thesis states for `x ≥ 0`). -/
theorem le_two_rpow (x : ℝ) : x ≤ (2 : ℝ) ^ x := by
  have h := FFExponent.logb_two_le_self (Real.rpow_pos_of_pos two_pos x)
  rwa [Real.logb_rpow two_pos (by norm_num)] at h

/-- Case 2 of the proof of `thm:OptimalExponentNF`, steps "Choice of `ε`", "Upper Bound on the
Code Length" and "Lower Bound on the Code Length" (`eq:NFBoundaryLengthUpperTE`,
`eq:NFBoundaryLengthLowerTE`). -/
theorem boundary_of_twoSided {e : ℕ → H} {τ σ : ℕ → ℝ} (π : ℕ ≃ Lam × Bool)
    (hτσ : ∀ n, τ n = σ (π n).1.1.1) (hτ : IsSemiAxes τ) (hEnt : EntropyBounds e τ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ ℓ : ℕ, 1 ≤ ℓ → c₁ / (ℓ : ℝ) ^ ((3 : ℝ) / 2) ≤ σ ℓ)
    (hup : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ ≤ c₂ / (ℓ : ℝ) ^ ((3 : ℝ) / 2)) :
    ∀ η : ℝ, 0 < η → ∃ c > 0, ∃ Cη > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n : ℕ, codeLength ε (ellipsoid e τ) = n ∧ c * ε ^ (-(4 / 3 : ℝ)) ≤ n ∧
        (n : ℝ) ≤ Cη * ε ^ (-(4 / 3 : ℝ) - η) := by
  intro η hη
  have hc12 : c₁ ≤ c₂ := by
    have h1 := hlow 1 le_rfl
    have h2 := hup 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, div_one] at h1 h2
    linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc12
  have hτ0 : 0 < τ 0 := hτ.2.1 0
  set c := 1 / 4 * (c₁ / 4) ^ ((4 : ℝ) / 3) with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  set A := 4 * (4 * c₂) ^ ((4 : ℝ) / 3) with hAdef
  have hA : 0 < A := by rw [hAdef]; positivity
  set B := 4 * √A * τ 0 + 1 with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 4 * √A * τ 0 := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hτ0.le
    rw [hBdef]; linarith
  have hlogB : 0 ≤ Real.logb 2 B := Real.logb_nonneg one_lt_two hB1
  set Cη := 1 + A * (Real.logb 2 B + 2) with hCηdef
  have hCη : 0 < Cη := by
    have := mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ Real.logb 2 B + 2)
    rw [hCηdef]; linarith
  set c₃ := c₁ * (2 : ℝ) ^ (-(3 / 2 : ℝ)) with hc₃
  have hc₃0 : 0 < c₃ := by rw [hc₃]; positivity
  set ε₀ := min (min (1 / 2) ((2 : ℝ) ^ (-(4 / η ^ 2)))) (min (c₃ / 4) (τ 0 / 2)) with hε₀
  have hε₀0 : 0 < ε₀ :=
    lt_min (lt_min (by norm_num) (Real.rpow_pos_of_pos two_pos _)) (lt_min (by linarith)
      (by linarith))
  refine ⟨c, hc0, Cη, hCη, ε₀, hε₀0, fun ε hε hεε => ?_⟩
  -- The three conditions of `eq:NFBoundaryEps`.
  have hε2 : ε < 1 / 2 :=
    lt_of_lt_of_le hεε ((min_le_left _ _).trans (min_le_left _ _))
  have hεη : ε < (2 : ℝ) ^ (-(4 / η ^ 2)) :=
    lt_of_lt_of_le hεε ((min_le_left _ _).trans (min_le_right _ _))
  have hε4 : 4 * ε ≤ c₃ := by
    have := lt_of_lt_of_le hεε ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hετ : 2 * ε < τ 0 := by
    have := lt_of_lt_of_le hεε ((min_le_right _ _).trans (min_le_right _ _)); linarith
  -- `s = 1/ε` and `t = log(1/ε)` (`eq:NFBoundaryEpsConsequences`).
  set s := ε⁻¹ with hsdef
  have hs0 : 0 < s := inv_pos.mpr hε
  have hs2 : 2 < s := by
    rw [hsdef, lt_inv_comm₀ two_pos hε]; linarith
  have hpow : ∀ x : ℝ, ε ^ (-x) = s ^ x := fun x => by
    rw [Real.rpow_neg hε.le, hsdef, Real.inv_rpow hε.le]
  set t := Real.logb 2 s with htdef
  have ht1 : 1 ≤ t := by
    rw [htdef, Real.le_logb_iff_rpow_le one_lt_two hs0, Real.rpow_one]; linarith
  have hs43 : 1 ≤ s ^ ((4 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  -- `log(1/ε) ≤ ε^{-η}` (`eq:NFBoundaryExpLinear`).
  have htη : t ≤ s ^ η := by
    have ht4 : 4 / η ^ 2 ≤ t := by
      rw [htdef, Real.le_logb_iff_rpow_le one_lt_two hs0]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (4 / η ^ 2) := Real.rpow_pos_of_pos two_pos _
      have : ε < ((2 : ℝ) ^ (4 / η ^ 2))⁻¹ := by rwa [← Real.rpow_neg two_pos.le]
      exact ((lt_inv_comm₀ hε h2).mp this).le
    have hs_eq : s = (2 : ℝ) ^ t := (Real.rpow_logb two_pos (by norm_num) hs0).symm
    have hη2 : 4 ≤ t * η ^ 2 := by rwa [div_le_iff₀ (by positivity)] at ht4
    have ht0 : 0 ≤ t * η / 2 := by positivity
    have h2x := le_two_rpow (t * η / 2)
    calc t ≤ (t * η / 2) ^ 2 := by
          linarith [mul_le_mul_of_nonneg_left hη2 (by linarith : (0 : ℝ) ≤ t)]
      _ ≤ ((2 : ℝ) ^ (t * η / 2)) ^ 2 := pow_le_pow_left₀ ht0 h2x 2
      _ = s ^ η := by
          rw [← Real.rpow_mul_natCast (by norm_num), hs_eq, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
  obtain ⟨n, hn, hnb⟩ := codeLength_upper hEnt hε (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · -- Lower bound on the code length (`eq:NFBoundaryLengthLowerTE`).
    have h1 := count_le_codeLength hτ hEnt hε hετ hn
    have h2 := (boundary_count π hτσ hτ hc₁ hlow hup (by positivity) hε4).1
    calc c * ε ^ (-(4 / 3 : ℝ)) = 1 / 4 * (c₁ / (4 * ε)) ^ ((4 : ℝ) / 3) := by
          rw [hpow, hcdef, show c₁ / (4 * ε) = c₁ / 4 * s by rw [hsdef]; field_simp,
            Real.mul_rpow (by positivity) hs0.le]
          ring
      _ ≤ countingFn τ (4 * ε) := h2
      _ ≤ n := h1
  · -- Upper bound on the code length (`eq:NFBoundaryLengthUpperTE`).
    have h2 := (boundary_count π hτσ hτ hc₁ hlow hup (by positivity : 0 < ε / 4)
      (by linarith)).2
    set m := (countingFn τ (ε / 4) : ℝ) with hm
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have hmA : m ≤ A * s ^ ((4 : ℝ) / 3) := by
      calc m ≤ 4 * (c₂ / (ε / 4)) ^ ((4 : ℝ) / 3) := h2
        _ = A * s ^ ((4 : ℝ) / 3) := by
          rw [show c₂ / (ε / 4) = 4 * c₂ * s by rw [hsdef]; field_simp,
            Real.mul_rpow (by positivity) hs0.le, hAdef]
          ring
    have hs43le : s ^ ((4 : ℝ) / 3) ≤ s ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq : √m ≤ √A * s := by
      calc √m ≤ √(A * s ^ 2) := Real.sqrt_le_sqrt (hmA.trans (by gcongr))
        _ = √A * s := by rw [Real.sqrt_mul hA.le, Real.sqrt_sq hs0.le]
    have hs1 : 1 ≤ s ^ 2 := one_le_pow₀ (by linarith)
    have harg : 4 * √m * τ 0 / ε + 1 ≤ B * s ^ 2 := by
      calc 4 * √m * τ 0 / ε + 1 = 4 * √m * τ 0 * s + 1 := by rw [hsdef, div_eq_mul_inv]
        _ ≤ 4 * (√A * s) * τ 0 * s + 1 := by gcongr
        _ = 4 * √A * τ 0 * s ^ 2 + 1 := by ring
        _ ≤ 4 * √A * τ 0 * s ^ 2 + 1 * s ^ 2 := by linarith
        _ = B * s ^ 2 := by rw [hBdef]; ring
    have hargnn : 0 ≤ 4 * √m * τ 0 / ε :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hτ0.le) hε.le
    have hlog0 : 0 ≤ Real.logb 2 (4 * √m * τ 0 / ε + 1) :=
      Real.logb_nonneg one_lt_two (by linarith)
    have hlogarg : Real.logb 2 (4 * √m * τ 0 / ε + 1) ≤ (Real.logb 2 B + 2) * t := by
      have hpos : 0 < 4 * √m * τ 0 / ε + 1 := by linarith
      calc Real.logb 2 (4 * √m * τ 0 / ε + 1) ≤ Real.logb 2 (B * s ^ 2) :=
            Real.logb_le_logb_of_le one_lt_two hpos harg
        _ = Real.logb 2 B + 2 * t := by
            rw [Real.logb_mul (ne_of_gt (by linarith)) (by positivity), Real.logb_pow, ← htdef]
            push_cast
            ring
        _ ≤ (Real.logb 2 B + 2) * t := by
            linarith [mul_nonneg hlogB (by linarith : (0 : ℝ) ≤ t - 1)]
    have hst : 1 ≤ s ^ ((4 : ℝ) / 3) * t := one_le_mul_of_one_le_of_one_le hs43 ht1
    calc (n : ℝ) ≤ 1 + m * Real.logb 2 (4 * √m * τ 0 / ε + 1) := hnb
      _ ≤ 1 + A * s ^ ((4 : ℝ) / 3) * ((Real.logb 2 B + 2) * t) := by
          gcongr ?_ + ?_
          · exact le_rfl
          · exact mul_le_mul hmA hlogarg hlog0 (by positivity)
      _ ≤ Cη * (s ^ ((4 : ℝ) / 3) * t) := by rw [hCηdef]; linarith
      _ ≤ Cη * (s ^ ((4 : ℝ) / 3) * s ^ η) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htη (by positivity)) hCη.le
      _ = Cη * ε ^ (-(4 / 3 : ℝ) - η) := by
          rw [← Real.rpow_add hs0, show -(4 / 3 : ℝ) - η = -((4 : ℝ) / 3 + η) by ring, hpow]

end Cases

/-! ### Powers of the degree -/

/-- `eq:NFBoundaryPowers`: `2√2 ℓ^{3/2} ≤ (2ℓ+1) √(2ℓ+3) ≤ 3√5 ℓ^{3/2}` for `ℓ ≥ 1`. -/
theorem degree_powers {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    2 * √2 * ℓ ^ ((3 : ℝ) / 2) ≤ (2 * ℓ + 1) * √(2 * ℓ + 3) ∧
      (2 * ℓ + 1) * √(2 * ℓ + 3) ≤ 3 * √5 * ℓ ^ ((3 : ℝ) / 2) := by
  have hl : 0 < ℓ := by linarith
  rw [NFSVBoundsTE.rpow_three_halves ℓ hl]
  have h1 : √2 * √ℓ ≤ √(2 * ℓ + 3) := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have h2 : √(2 * ℓ + 3) ≤ √5 * √ℓ := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
  have hs : 0 ≤ √ℓ := Real.sqrt_nonneg _
  have hs2 : 0 ≤ √2 := Real.sqrt_nonneg _
  constructor
  · calc 2 * √2 * (ℓ * √ℓ) = (2 * ℓ) * (√2 * √ℓ) := by ring
      _ ≤ (2 * ℓ + 1) * √(2 * ℓ + 3) :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  · calc (2 * ℓ + 1) * √(2 * ℓ + 3) ≤ (3 * ℓ) * (√5 * √ℓ) :=
          mul_le_mul (by linarith) h2 (Real.sqrt_nonneg _) (by linarith)
      _ = 3 * √5 * (ℓ * √ℓ) := by ring

/-- `ℓ θ^ℓ ≤ 1/(θ⁻¹ - 1)` for `0 < θ < 1` (Bernoulli's inequality), so
`M = sup_ℓ ℓ θ^ℓ` is finite (Case 1 of `thm:OptimalExponentNFTM`). -/
theorem mul_pow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ℓ : ℕ) :
    (ℓ : ℝ) * θ ^ ℓ ≤ 1 / (θ⁻¹ - 1) := by
  have hh : 0 < θ⁻¹ - 1 := by rw [sub_pos]; exact (one_lt_inv₀ hθ0).mpr hθ1
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ θ⁻¹ - 1 by linarith) ℓ
  rw [show 1 + (θ⁻¹ - 1) = θ⁻¹ by ring] at hb
  rw [le_div_iff₀ hh]
  have hθℓ : 0 < θ ^ ℓ := pow_pos hθ0 ℓ
  have h1 : θ ^ ℓ * θ⁻¹ ^ ℓ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
  nlinarith [mul_le_mul_of_nonneg_left hb hθℓ.le]

/-- `lem:NFSingularValuesPositive` for the TE singular values alone (the TM part of the Lean
lemma is instantiated with the TE multipole and a nonnegative square root). -/
theorem te_pos (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    {a k Z R : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (haR : a ≤ R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {E : Type*} [NormedAddCommGroup E] (M : E) (hM : M ≠ 0) (σ nMout : ℝ)
    (hσ : σ = k ^ 2 * Z * ‖M‖ * nMout) (hMout0 : 0 ≤ nMout)
    (hMout : nMout ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2) : 0 < σ := by
  have hS : 0 ≤ 1 / k ^ 2 *
      (‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 +
        (ℓ : ℝ) * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2) := by positivity
  exact (nfSingularValuesPositive j y hsum a k Z R ha hk hZ haR ℓ hℓ M M σ _ nMout _ hM hM hσ
    rfl hMout0 hMout (Real.sqrt_nonneg _) (Real.sq_sqrt hS)).2.1

/-- `lem:NFSingularValuesPositive` for the TM singular values alone (the TE part of the Lean
lemma is instantiated with the TM multipole and `R |h_ℓ^(1)(kR)|`). -/
theorem tm_pos (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    {a k Z R : ℝ} (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (haR : a ≤ R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {E : Type*} [NormedAddCommGroup E] (N : E) (hN : N ≠ 0) (σ nNout : ℝ)
    (hσ : σ = k ^ 2 * Z * ‖N‖ * nNout) (hNout0 : 0 ≤ nNout)
    (hNout : nNout ^ 2 = 1 / k ^ 2 *
      (‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 +
        ℓ * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2)) : 0 < σ := by
  have hR : 0 < R := ha.trans_le haR
  exact (nfSingularValuesPositive j y hsum a k Z R ha hk hZ haR ℓ hℓ N N _ σ
    (R * ‖hankel1 j y ℓ (k * R)‖) nNout hN hN rfl hσ (by positivity) (by ring) hNout0 hNout).2.2

/-! ### Near-field classes -/

section NearField

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

attribute [local instance] InnerProductSpace.complexToReal

/-- Case 1 of `thm:OptimalExponentNF` for a near-field class whose semi axes are positive and
satisfy `σ_ℓ ≤ C q^ℓ` (`eq:NFClassGeometric`); also used for `thm:OptimalExponentNFTM`. -/
theorem outside_of_geometric [CompleteSpace H] (σ : ℕ → ℝ) (u : Lam → H)
    (hEntropy : ∀ (e : ℕ → H) (τ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes τ →
      IsCompact (ellipsoid e τ) ∧ EntropyBounds e τ)
    (hEll : (∀ ℓ, 1 ≤ ℓ → 0 < σ ℓ) → Tendsto σ atTop (𝓝 0) →
      ∃ (π : ℕ ≃ Lam × Bool) (e : ℕ → H), Orthonormal ℝ e ∧
        IsSemiAxes (fun n => σ (π n).1.1.1) ∧
        (∀ n, e n = (if (π n).2 then Complex.I else 1) • u (π n).1) ∧
        nfClass σ u = ellipsoid e (fun n => σ (π n).1.1.1))
    (hpos : ∀ ℓ, 1 ≤ ℓ → 0 < σ ℓ) {C q : ℝ} (hC : 0 < C) (hq0 : 0 < q) (hq1 : q < 1)
    (hσC : ∀ ℓ, 1 ≤ ℓ → σ ℓ ≤ C * q ^ ℓ) :
    IsCompact (nfClass σ u) ∧
      (∃ M > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ n : ℕ, codeLength ε (nfClass σ u) = n ∧ (n : ℝ) ≤ M * Real.logb 2 (1 / ε) ^ 3) ∧
      optExp (nfClass σ u) = ⊤ := by
  -- The semi axes tend to zero, so the class is an ellipsoid (`rem:NFClassEllipsoid`).
  have hlim : Tendsto σ atTop (𝓝 0) := by
    have hg : Tendsto (fun ℓ : ℕ => C * q ^ ℓ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      ((eventually_ge_atTop 1).mono fun ℓ hℓ => (hpos ℓ hℓ).le)
      ((eventually_ge_atTop 1).mono fun ℓ hℓ => hσC ℓ hℓ)
  obtain ⟨π, e, he, hτ, -, hK⟩ := hEll hpos hlim
  obtain ⟨hcomp, hEnt⟩ := hEntropy e _ he hτ
  obtain ⟨M, hM, ε₀, hε₀, hb⟩ :=
    logCube_of_geometric π (fun n => rfl) hτ hEnt hC hq0 hq1 hσC
  rw [hK]
  exact ⟨hcomp, ⟨M, hM, ε₀, hε₀, hb⟩, optExp_eq_top_of_logCube hM hε₀ hb⟩

end NearField

end NFExponent

open NFExponent

section NearFieldTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

attribute [local instance] InnerProductSpace.complexToReal

/-- **Theorem (Optimal Exponent of the TE Near Fields)**, `thm:OptimalExponentNF`.
The TE near-field class `K^TE_R = nfClass (σ^TE_·(R)) u` on `S_R`, `R ≥ a`, satisfies
(i) for `R > a`: `K^TE_R` is compact, `L(ε, K^TE_R) ∈ O(log³(1/ε))` and `γ*(K^TE_R) = ∞`
(`eq:OptimalExponentNF_out`);
(ii) for `R = a`: `K^TE_a` is compact, for every `η > 0` there are `c, C_η > 0` with
`c ε^{-4/3} ≤ L(ε, K^TE_a) ≤ C_η ε^{-4/3-η}` for all sufficiently small `ε`
(`eq:OptimalExponentNF_length`), and `γ*(K^TE_a) = 3/4` (`eq:OptimalExponentNF_boundary`).
The hypotheses are listed in the header of this file. -/
theorem optimalExponentNF [CompleteSpace H] (j y : ℕ → ℝ → ℝ)
    -- Olver et al. (10.49.17), (10.49.18)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (k Z a : ℝ) (hk : 0 < k) (hZ : 0 < Z) (ha : 0 < a)
    {E : Type*} [NormedAddCommGroup E]
    (σ : ℕ → ℝ → ℝ) (Mreg : ℕ → E) (Mout : ℕ → ℝ → ℝ)
    -- `thm:NFSingularValues`: the regular multipoles are nonzero
    (hMreg_ne : ∀ ℓ : ℕ, 1 ≤ ℓ → Mreg ℓ ≠ 0)
    -- `eq:NF_sv_product` (`eq:NFSVProduct`)
    (hσ : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → σ ℓ R = k ^ 2 * Z * ‖Mreg ℓ‖ * Mout ℓ R)
    -- `eq:norm_M_out`
    (hMout_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → 0 ≤ Mout ℓ R)
    (hMout : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R →
      Mout ℓ R ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2)
    -- `eq:MregNormBound`
    (hMreg_upper : ∀ (ℓ : ℕ), 1 ≤ ℓ →
      ‖Mreg ℓ‖ ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2))
    -- `eq:MregNormLower`
    (hMreg_lower : ∀ (ℓ : ℕ), 1 ≤ ℓ → (k * a) ^ 2 ≤ 2 * ℓ + 3 →
      1 / 4 * (k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * ((2 * ℓ + 1)‼ : ℝ) ^ 2)) ≤
        ‖Mreg ℓ‖ ^ 2)
    -- `cor:EllipsoidEntropy`
    (hEntropy : ∀ (e : ℕ → H) (τ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes τ →
      IsCompact (ellipsoid e τ) ∧ EntropyBounds e τ)
    (R : ℝ) (haR : a ≤ R) (u : Lam → H)
    -- `rem:NFClassEllipsoid` with `def:NFClassSemiAxes` (two real directions per pair)
    (hEll : (∀ ℓ : ℕ, 1 ≤ ℓ → 0 < σ ℓ R) → Tendsto (fun ℓ => σ ℓ R) atTop (𝓝 0) →
      ∃ (π : ℕ ≃ Lam × Bool) (e : ℕ → H), Orthonormal ℝ e ∧
        IsSemiAxes (fun n => σ (π n).1.1.1 R) ∧
        (∀ n, e n = (if (π n).2 then Complex.I else 1) • u (π n).1) ∧
        nfClass (fun ℓ => σ ℓ R) u = ellipsoid e (fun n => σ (π n).1.1.1 R)) :
    (a < R →
      IsCompact (nfClass (fun ℓ => σ ℓ R) u) ∧
      (∃ M > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ n : ℕ, codeLength ε (nfClass (fun ℓ => σ ℓ R) u) = n ∧
          (n : ℝ) ≤ M * Real.logb 2 (1 / ε) ^ 3) ∧
      optExp (nfClass (fun ℓ => σ ℓ R) u) = ⊤) ∧
    (R = a →
      IsCompact (nfClass (fun ℓ => σ ℓ R) u) ∧
      (∀ η : ℝ, 0 < η → ∃ c > 0, ∃ Cη > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ n : ℕ, codeLength ε (nfClass (fun ℓ => σ ℓ R) u) = n ∧
          c * ε ^ (-(4 / 3 : ℝ)) ≤ n ∧ (n : ℝ) ≤ Cη * ε ^ (-(4 / 3 : ℝ) - η)) ∧
      optExp (nfClass (fun ℓ => σ ℓ R) u) = ENNReal.ofReal (3 / 4)) := by
  -- `lem:NFSingularValuesPositive`.
  have hpos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ R' : ℝ, a ≤ R' → 0 < σ ℓ R' := fun ℓ hℓ R' hR' =>
    te_pos j y hsum ha hk hZ hR' hℓ (Mreg ℓ) (hMreg_ne ℓ hℓ) (σ ℓ R') (Mout ℓ R')
      (hσ ℓ hℓ R' hR') (hMout_nonneg ℓ hℓ R' hR') (hMout ℓ hℓ R' hR')
  -- `prop:NFSVBoundTE` and `prop:NFSVLowerTE`.
  have hbound : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ R ≤ k * Z * a ^ ((3 : ℝ) / 2) *
      Real.exp (2 * (k * R) ^ 2) / ((2 * ℓ + 1) * √(2 * ℓ + 3)) * (a / R) ^ ℓ :=
    fun ℓ hℓ => nfSVBoundTE j y hsum k Z a hk ha σ (fun ℓ => ‖Mreg ℓ‖) Mout hσ hMout_nonneg
      hMout (fun ℓ _ => norm_nonneg _) hMreg_upper hZ ℓ hℓ R haR
  refine ⟨fun haR' => ?_, fun hRa => ?_⟩
  · -- Case 1: `R > a`, with `q = a/R` and `C = k Z a^{3/2} e^{2(kR)²}/(3√5)`
    -- (`eq:NFClassGeometric`).
    have hR : 0 < R := ha.trans haR'
    refine outside_of_geometric (fun ℓ => σ ℓ R) u hEntropy hEll (fun ℓ hℓ => hpos ℓ hℓ R haR)
      (C := k * Z * a ^ ((3 : ℝ) / 2) * Real.exp (2 * (k * R) ^ 2) / (3 * √5)) (q := a / R)
      (by positivity) (by positivity) ((div_lt_one hR).mpr haR') fun ℓ hℓ => ?_
    have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    -- `(2ℓ+1) √(2ℓ+3) ≥ 3√5`.
    have h35 : 3 * √5 ≤ (2 * (ℓ : ℝ) + 1) * √(2 * ℓ + 3) :=
      mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
        (by linarith)
    refine (hbound ℓ hℓ).trans ?_
    gcongr
  · -- Case 2: `R = a`.
    cases hRa
    have hR1 : a / a = 1 := div_self ha.ne'
    -- The two-sided bound `eq:NF_boundary_twosided`.
    set c₂ := k * Z * a ^ ((3 : ℝ) / 2) * Real.exp (2 * (k * a) ^ 2) / (2 * √2) with hc₂def
    have hup : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ a ≤ c₂ / (ℓ : ℝ) ^ ((3 : ℝ) / 2) := by
      intro ℓ hℓ
      have hb := hbound ℓ hℓ
      rw [hR1, one_pow, mul_one] at hb
      have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hpw := (degree_powers hl).1
      have hlp : 0 < (ℓ : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      refine hb.trans ?_
      rw [hc₂def, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpw
    set clow := k * Z * a ^ ((3 : ℝ) / 2) / (6 * √5) with hclow
    have hlowbig : ∀ ℓ : ℕ, 1 ≤ ℓ → (k * a) ^ 2 ≤ 2 * ℓ + 3 →
        clow / (ℓ : ℝ) ^ ((3 : ℝ) / 2) ≤ σ ℓ a := by
      intro ℓ hℓ hka
      have hlb := nfSVLowerTE j y hsum k Z a hk ha σ (fun ℓ => ‖Mreg ℓ‖) Mout hσ hMout_nonneg
        hMout (fun ℓ _ => norm_nonneg _) hMreg_lower hZ a le_rfl ℓ hℓ hka
      rw [hR1, one_pow, mul_one] at hlb
      have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hpw := (degree_powers hl).2
      have hlp : 0 < (ℓ : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      refine le_trans ?_ hlb
      rw [hclow, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    -- The finitely many remaining degrees have positive semi axes.
    set ℓ₀ := ⌈(k * a) ^ 2⌉₊ with hℓ₀
    obtain ⟨ℓm, hℓm, hmin⟩ := (Finset.Icc 1 (ℓ₀ + 1)).exists_min_image
      (fun ℓ : ℕ => σ ℓ a * (ℓ : ℝ) ^ ((3 : ℝ) / 2)) ⟨1, by simp⟩
    have hℓm1 : 1 ≤ ℓm := (Finset.mem_Icc.mp hℓm).1
    have hm₀ : 0 < σ ℓm a * (ℓm : ℝ) ^ ((3 : ℝ) / 2) :=
      mul_pos (hpos ℓm hℓm1 a le_rfl) (Real.rpow_pos_of_pos (by exact_mod_cast hℓm1) _)
    set c₁ := min clow (σ ℓm a * (ℓm : ℝ) ^ ((3 : ℝ) / 2)) with hc₁def
    have hc₁ : 0 < c₁ := lt_min (by positivity) hm₀
    have hlow : ∀ ℓ : ℕ, 1 ≤ ℓ → c₁ / (ℓ : ℝ) ^ ((3 : ℝ) / 2) ≤ σ ℓ a := by
      intro ℓ hℓ
      have hlp : 0 < (ℓ : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hℓ) _
      by_cases hℓ0 : ℓ ≤ ℓ₀ + 1
      · rw [div_le_iff₀ hlp]
        exact (min_le_right _ _).trans (hmin ℓ (Finset.mem_Icc.mpr ⟨hℓ, hℓ0⟩))
      · have hka : (k * a) ^ 2 ≤ 2 * ℓ + 3 := by
          have h1 : (k * a) ^ 2 ≤ ℓ₀ := Nat.le_ceil _
          have h2 : (ℓ₀ : ℝ) ≤ ℓ := by exact_mod_cast (by omega : ℓ₀ ≤ ℓ)
          linarith
        exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hlp.le)
          (hlowbig ℓ hℓ hka)
    -- The semi axes tend to zero, so the class is an ellipsoid (`rem:NFClassEllipsoid`).
    have hlim : Tendsto (fun ℓ => σ ℓ a) atTop (𝓝 0) := by
      have hg : Tendsto (fun ℓ : ℕ => c₂ / (ℓ : ℝ) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
        ((eventually_ge_atTop 1).mono fun ℓ hℓ => (hpos ℓ hℓ a le_rfl).le)
        ((eventually_ge_atTop 1).mono fun ℓ hℓ => hup ℓ hℓ)
    obtain ⟨π, e, he, hτ, -, hK⟩ := hEll (fun ℓ hℓ => hpos ℓ hℓ a le_rfl) hlim
    obtain ⟨hcomp, hEnt⟩ := hEntropy e _ he hτ
    have hlen := boundary_of_twoSided (σ := fun ℓ => σ ℓ a) π (fun n => rfl) hτ hEnt hc₁ hlow
      hup
    rw [hK]
    exact ⟨hcomp, hlen, optExp_eq_three_quarters hlen⟩

/-- **Theorem (Optimal Exponent of the TM Near Fields)**, `thm:OptimalExponentNFTM`.
The TM near-field class `K^TM_R = nfClass (σ^TM_·(R)) u` on `S_R`, `R ≥ a`, satisfies
(i) for `R > a`: `K^TM_R` is compact, `L(ε, K^TM_R) ∈ O(log³(1/ε))` and `γ*(K^TM_R) = ∞`;
(ii) for `R = a`: `K^TM_a` is unbounded and `L(ε, K^TM_a) = ∞` for every `ε > 0`.
The hypotheses are listed in the header of this file. -/
theorem optimalExponentNFTM [CompleteSpace H] (j y : ℕ → ℝ → ℝ)
    -- Olver et al. (10.53.1)
    (hser : ∀ (ℓ : ℕ) (x : ℝ), 0 < x → j ℓ x = x ^ ℓ * ∑' n, besselTerm ℓ x n)
    -- Olver et al. (10.49.17), (10.49.18)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    -- `eq:xf_derivative` (Olver et al. (10.51.2)) for `j` and for `h^(1)`
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t => t * j ℓ t) (x * j (ℓ - 1) x - ℓ * j ℓ x) x)
    (hrecH : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t)
        ((x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x) x)
    (k Z a : ℝ) (hk : 0 < k) (hZ : 0 < Z) (ha : 0 < a)
    {E : Type*} [NormedAddCommGroup E]
    (σ : ℕ → ℝ → ℝ) (Nreg : ℕ → E) (Nout : ℕ → ℝ → ℝ)
    -- `thm:NFSingularValues`: the regular multipoles are nonzero
    (hNreg_ne : ∀ ℓ : ℕ, 1 ≤ ℓ → Nreg ℓ ≠ 0)
    -- `eq:NF_sv_product` (`eq:NFSVProduct`)
    (hσ : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → σ ℓ R = k ^ 2 * Z * ‖Nreg ℓ‖ * Nout ℓ R)
    -- `eq:NregNormBound`
    (hNreg_upper : ∀ (ℓ : ℕ), 1 ≤ ℓ → ‖Nreg ℓ‖ ^ 2 ≤ 5 / (2 * k ^ 2) *
      (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * ((2 * ℓ - 1)‼ : ℝ) ^ 2)))
    -- `eq:norm_N_out`
    (hNout_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → 0 ≤ Nout ℓ R)
    (hNout : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → Nout ℓ R ^ 2 = 1 / k ^ 2 *
      (‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 +
        ℓ * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2))
    -- `eq:NF_sv_TM` at `R = a` (`def:NFSingularValuesBoundary`)
    (hTMa : ∀ ℓ : ℕ, 1 ≤ ℓ → σ ℓ a = Z *
      √(∫ r in (0 : ℝ)..a,
        (deriv (fun s => s * j ℓ (k * s)) r ^ 2 + (ℓ : ℝ) * (ℓ + 1) * j ℓ (k * r) ^ 2)) *
      √(‖deriv (fun s : ℝ => (s : ℂ) * hankel1 j y ℓ (k * s)) a‖ ^ 2 +
        (ℓ : ℝ) * (ℓ + 1) * ‖hankel1 j y ℓ (k * a)‖ ^ 2))
    -- `cor:EllipsoidEntropy`
    (hEntropy : ∀ (e : ℕ → H) (τ : ℕ → ℝ), Orthonormal ℝ e → IsSemiAxes τ →
      IsCompact (ellipsoid e τ) ∧ EntropyBounds e τ)
    (R : ℝ) (haR : a ≤ R) (u : Lam → H)
    -- notation of the section: the left singular vectors are normalized
    (hu : ∀ p : Lam, ‖u p‖ = 1)
    -- `rem:NFClassEllipsoid` with `def:NFClassSemiAxes` (two real directions per pair)
    (hEll : (∀ ℓ : ℕ, 1 ≤ ℓ → 0 < σ ℓ R) → Tendsto (fun ℓ => σ ℓ R) atTop (𝓝 0) →
      ∃ (π : ℕ ≃ Lam × Bool) (e : ℕ → H), Orthonormal ℝ e ∧
        IsSemiAxes (fun n => σ (π n).1.1.1 R) ∧
        (∀ n, e n = (if (π n).2 then Complex.I else 1) • u (π n).1) ∧
        nfClass (fun ℓ => σ ℓ R) u = ellipsoid e (fun n => σ (π n).1.1.1 R)) :
    (a < R →
      IsCompact (nfClass (fun ℓ => σ ℓ R) u) ∧
      (∃ M > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ n : ℕ, codeLength ε (nfClass (fun ℓ => σ ℓ R) u) = n ∧
          (n : ℝ) ≤ M * Real.logb 2 (1 / ε) ^ 3) ∧
      optExp (nfClass (fun ℓ => σ ℓ R) u) = ⊤) ∧
    (R = a →
      ¬ Bornology.IsBounded (nfClass (fun ℓ => σ ℓ R) u) ∧
      ∀ ε : ℝ, 0 < ε → codeLength ε (nfClass (fun ℓ => σ ℓ R) u) = ⊤) := by
  -- `lem:NFSingularValuesPositive`.
  have hpos : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ R' : ℝ, a ≤ R' → 0 < σ ℓ R' := fun ℓ hℓ R' hR' =>
    tm_pos j y hsum ha hk hZ hR' hℓ (Nreg ℓ) (hNreg_ne ℓ hℓ) (σ ℓ R') (Nout ℓ R')
      (hσ ℓ hℓ R' hR') (hNout_nonneg ℓ hℓ R' hR') (hNout ℓ hℓ R' hR')
  refine ⟨fun haR' => ?_, fun hRa => ?_⟩
  · -- Case 1: `R > a`.  `σ^TM_ℓ(R) ≤ A ℓ (a/R)^ℓ ≤ A M q^ℓ` (`eq:NFClassGeometricTM`) with
    -- `a/R < q < 1`, `θ = a/(Rq)` and `M = sup_ℓ ℓ θ^ℓ`.
    have hR : 0 < R := ha.trans haR'
    have hρ0 : 0 < a / R := by positivity
    have hρ1 : a / R < 1 := (div_lt_one hR).mpr haR'
    set q := (a / R + 1) / 2 with hqdef
    have hq0 : 0 < q := by rw [hqdef]; positivity
    have hq1 : q < 1 := by rw [hqdef]; linarith
    set θ := a / R / q with hθdef
    have hθ0 : 0 < θ := by rw [hθdef]; positivity
    have hθ1 : θ < 1 := by rw [hθdef, div_lt_one hq0, hqdef]; linarith
    set A := Z * √(5 * a / 6) * ((k * R) ^ 2 + 2) * Real.exp (2 * (k * R) ^ 2) / (k * R)
      with hAdef
    have hA : 0 < A := by
      have : 0 < √(5 * a / 6) := Real.sqrt_pos.mpr (by positivity)
      rw [hAdef]; positivity
    have hM0 : 0 < 1 / (θ⁻¹ - 1) := by
      have : 0 < θ⁻¹ - 1 := by rw [sub_pos]; exact (one_lt_inv₀ hθ0).mpr hθ1
      positivity
    refine NFExponent.outside_of_geometric (fun ℓ => σ ℓ R) u hEntropy hEll
      (fun ℓ hℓ => hpos ℓ hℓ R haR) (C := A * (1 / (θ⁻¹ - 1))) (q := q) (mul_pos hA hM0) hq0 hq1
      fun ℓ hℓ => ?_
    have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    -- `prop:NFSVBoundTM`.
    have hb := nfSVBoundTM j y hsum hrecH a k Z R ha hk hZ haR ℓ hℓ (Nreg ℓ) (σ ℓ R) (Nout ℓ R)
      (hσ ℓ hℓ R haR) (hNreg_upper ℓ hℓ) (hNout_nonneg ℓ hℓ R haR) (hNout ℓ hℓ R haR)
    have hsq : √(5 * a / (2 * (2 * ℓ + 1))) ≤ √(5 * a / 6) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    have hlin : (k * R) ^ 2 + 2 * ℓ ≤ ((k * R) ^ 2 + 2) * ℓ := by
      linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (k * R))]
    have hρ : (a / R) ^ ℓ = θ ^ ℓ * q ^ ℓ := by
      rw [← mul_pow, hθdef, div_mul_cancel₀ _ hq0.ne']
    have hθℓ := NFExponent.mul_pow_le hθ0 hθ1 ℓ
    calc σ ℓ R ≤ Z * √(5 * a / (2 * (2 * ℓ + 1))) * ((k * R) ^ 2 + 2 * ℓ) *
          Real.exp (2 * (k * R) ^ 2) / (k * R) * (a / R) ^ ℓ := hb
      _ ≤ Z * √(5 * a / 6) * (((k * R) ^ 2 + 2) * ℓ) *
          Real.exp (2 * (k * R) ^ 2) / (k * R) * (a / R) ^ ℓ := by
          have : 0 ≤ (k * R) ^ 2 + 2 * (ℓ : ℝ) := by positivity
          gcongr
      _ = A * ((ℓ : ℝ) * θ ^ ℓ) * q ^ ℓ := by rw [hAdef, hρ]; ring
      _ ≤ A * (1 / (θ⁻¹ - 1)) * q ^ ℓ := by gcongr
  · -- Case 2: `R = a`.
    cases hRa
    -- `σ^TM_ℓ(a) ∼ Z √a/(√2 k a) ℓ^{1/2} → ∞` (`eq:NF_sv_TM_asym`).
    have hasym := nfSingularValuesAsymptotic j y hser hsum hrec hrecH hk ha hZ le_rfl
      (fun ℓ => k ^ 2 * Z * a * ‖hankel1 j y ℓ (k * a)‖ *
        √(∫ r in (0 : ℝ)..a, j ℓ (k * r) ^ 2 * r ^ 2))
      (fun ℓ => σ ℓ a) (fun _ _ => rfl) hTMa
    have hequiv := hasym.2.2.1.trans hasym.2.2.2
    have hg : Tendsto (fun ℓ : ℕ => Z * √a / (√2 * k * a) * (ℓ : ℝ) ^ (1 / 2 : ℝ) * (a / a) ^ ℓ)
        atTop atTop := by
      have hc : 0 < Z * √a / (√2 * k * a) := by
        have : 0 < √a := Real.sqrt_pos.mpr ha
        positivity
      have h1 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc
      refine h1.congr fun ℓ => ?_
      simp [div_self ha.ne']
    have hinf : Tendsto (fun ℓ => σ ℓ a) atTop atTop := hequiv.symm.tendsto_atTop hg
    -- The element `σ_ℓ u_{ℓ0}` of the class has the norm `σ_ℓ`.
    have hmem : ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∃ f ∈ nfClass (fun ℓ => σ ℓ a) u, ‖f‖ = σ ℓ a := by
      intro ℓ hℓ
      classical
      let p₀ : Lam := (Subtype.mk ⟨ℓ, 0⟩ ⟨hℓ, by simp⟩ : Lam)
      have hx : (fun p : Lam => ‖(if p = p₀ then (1 : ℂ) else 0)‖ ^ 2) =
          fun p => if p = p₀ then (1 : ℝ) else 0 := by
        funext p; split_ifs <;> simp
      refine ⟨((σ ℓ a : ℝ) : ℂ) • u p₀, ?_, ?_⟩
      · simp only [nfClass, Set.mem_ofPred_eq]
        refine ⟨fun p => if p = p₀ then 1 else 0, ?_, ?_, ?_⟩
        · rw [hx]; exact (hasSum_ite_eq p₀ (1 : ℝ)).summable
        · simp only [hx, tsum_ite_eq, le_refl]
        · have hf0 : ∀ p ≠ p₀,
              (((σ p.1.1 a : ℝ) : ℂ) * (if p = p₀ then (1 : ℂ) else 0)) • u p = 0 := by
            intro p hp; rw [ite_eq_right hp, mul_zero, zero_smul]
          have hs := hasSum_single p₀ hf0
          rw [ite_eq_left rfl, mul_one] at hs
          exact hs
      · rw [norm_smul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hpos ℓ hℓ a le_rfl)]
    -- Hence the class is not contained in any ball.
    have hunb : ∀ C : ℝ, ∃ f ∈ nfClass (fun ℓ => σ ℓ a) u, C < ‖f‖ := by
      intro C
      obtain ⟨ℓ, hℓC, hℓ1⟩ :=
        ((hinf.eventually_gt_atTop C).and (eventually_ge_atTop 1)).exists
      obtain ⟨f, hf, hfn⟩ := hmem ℓ hℓ1
      exact ⟨f, hf, hfn ▸ hℓC⟩
    refine ⟨fun hb => ?_, fun ε hε => ?_⟩
    · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
      obtain ⟨f, hf, hfC⟩ := hunb C
      exact absurd (hC f hf) (not_le.mpr hfC)
    · -- A pair of length `ν` would give a finite `2ε`-covering (`lem:CodeLengthLower`).
      by_contra hne
      obtain ⟨ν, hν, -, -⟩ := exists_of_codeLength_ne_top hne
      have hle := coveringNumber_two_mul_le hν
      obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, coveringNumber (2 * ε) (nfClass (fun ℓ => σ ℓ a) u) = K₂ :=
        ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle) |>.imp
          fun _ h => h.symm
      obtain ⟨s, ⟨-, hcov⟩, -⟩ := exists_covering_of_coveringNumber_eq hK₂
      obtain ⟨f, hf, hfC⟩ := hunb (2 * ε + ∑ c ∈ s, ‖c‖)
      obtain ⟨c, hcs, hfc⟩ := hcov f hf
      have h1 : ‖f‖ ≤ ‖c‖ + ‖f - c‖ := norm_le_norm_add_norm_sub' f c
      have h2 : ‖c‖ ≤ ∑ c ∈ s, ‖c‖ :=
        Finset.single_le_sum (f := fun c => ‖c‖) (fun _ _ => norm_nonneg _) hcs
      linarith

end NearFieldTheorems

end Thesis
