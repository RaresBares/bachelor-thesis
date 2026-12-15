/-
Theorem (Effective Best M-Term Approximation Rate of the Near Fields Outside the Sources),
proofs/18_EffectiveExponentNF.tex, label `thm:EffectiveExponentNF`.

Let `R ∈ ℝ` with `R > a`, let `s ∈ {TE, TM}`, let `K^s_R` be the near-field class of type `s`
on `S_R` (`def:NearFieldClasses`), and let `D^s_R` be the multipole dictionary of type `s` on
`S_R` (`def:NFDictionary`).  Then
  `γ_eff(K^s_R, D^s_R) = ∞ = γ*(K^s_R)`,                       (`eq:EffectiveExponentNF_out`)
hence `K^s_R` is optimally representable by `D^s_R` (`def:optimal_dictionary`).

Theorem (Effective Best M-Term Approximation Rate of the TE Near Fields on the Source
Boundary), same file, label `thm:EffectiveExponentNFBoundary`.

Let `R = a`, let `K^TE_a` be the TE near-field class on `S_a`, let `D^TE_a` be the multipole
dictionary of type TE on `S_a`, and let `η ∈ ℝ_{>0}`.  Then
  `3/4 + η ≥ γ*(K^TE_a) ≥ γ_eff(K^TE_a, D^TE_a) ≥ 3/4`.     (`eq:EffectiveExponentNF_boundary`)

Setting.  The setting is that of `ThesisLean/NFTruncationBoundary.lean`: `H` is the complex
Hilbert space `F = L²(S_R; ℂ³)`, the index set `Λ` is `NFTruncationBoundary.Lam`, the left
singular vectors `u^s_{ℓm}` are a family `u : Lam → H`, the near-field class is
`nfClass σ u` (`def:NearFieldClasses`, `eq:NFClassElement`), the multipole dictionary is
`IsNFDictionary u e φ` (`def:NFDictionary`), and `effError`, `effExp`, `OptimallyRepresentable`
are `def:effective_exponent` and `def:optimal_dictionary`; `optExp` and `codeLength` are
`def:CodeLength` of `ThesisLean/CodeLength.lean`.  The case `s = TE` and the case `s = TM` of
`thm:EffectiveExponentNF` are the two theorems `effectiveExponentNF_TE` and
`effectiveExponentNF_TM`.

The Lean forms of the following results are used (not assumed):
`lem:NFTruncationError` (`nfTruncationError`), `lem:NFLargestDegree`
(`largestAdmittedDegree`), `lem:ExpBeatsPower` (`expBeatsPower_nat`), `prop:NFSVBoundTE`
(`nfSVBoundTE`) and `prop:NFSVBoundTM` (`nfSVBoundTM`).  The geometric decay
`eq:NFClassGeometric` (TE) and `eq:NFClassGeometricTM` (TM) of the proofs of
`thm:OptimalExponentNF` and `thm:OptimalExponentNFTM`, and the upper bound of
`eq:NF_boundary_twosided` (with `eq:NFBoundaryPowers`), are derived here from these
propositions, exactly as in those proofs.

Assumptions.
* The hypotheses of `prop:NFSVBoundTE` (`nfSVBoundTE`) resp. `prop:NFSVBoundTM`
  (`nfSVBoundTM`), with the same names:
  - `hsum`: Olver et al. (10.49.17), (10.49.18),
    `j_ℓ(x)² + y_ℓ(x)² = ∑_{m=0}^ℓ s_m(ℓ+1/2) / x^(2m+2)` for `x > 0`;
  - `hrec` (TM only): the recurrence `eq:xf_derivative` (Olver et al. (10.51.2)) for `h^(1)`;
  - `hσ`: `eq:NF_sv_product` of `thm:NFSingularValues` (`eq:NFSVProduct`),
    `σ^TE_ℓ(R) = k² Z ‖M^reg_ℓ‖ ‖M^out_ℓ(R)‖`, `σ^TM_ℓ(R) = k² Z ‖N^reg_ℓ‖ ‖N^out_ℓ(R)‖`;
  - `hMout_nonneg`, `hMout`, `hNout0`, `hNout`: `eq:norm_M_out`, `eq:norm_N_out` of
    `lem:MultipoleNorms` (for `R = a` the defining convention of the notation);
  - `hMreg_nonneg`, `hMreg_upper`, `hNreg`: `eq:MregNormBound`, `eq:NregNormBound` of
    `prop:FFSingularValueBounds` (i).
  The nonnegativity of the singular values (first sentence of the proof of
  `lem:NFTruncationError`) follows from `hσ`.
* `hu`: the left singular vectors `u^s_{ℓm}` are orthonormal (`rem:NFLeftSingularOrthonormal`,
  from `lem:MultipoleNorms`).
* `hcompact`: `K^s_R` is compact (`thm:OptimalExponentNF` (i) for TE, `thm:OptimalExponentNFTM`
  (i) for TM, `thm:OptimalExponentNF` (ii) on the boundary).
* `heo`: `thm:effexp_le_optexp` (Elbrächter et al., Theorem V.3): for every nonempty compact
  `C ⊆ H` and every dictionary `ψ`, `γ_eff(C, ψ) ≤ γ*(C)`.  For this, `H` is complete.
* `hlower` (boundary only): the lower bound in `eq:OptimalExponentNF_length` of
  `thm:OptimalExponentNF` (ii): there are `c, ε₁ > 0` with `c ε^(-4/3) ≤ L(ε, K^TE_a)` for
  `0 < ε < ε₁` (stated for finite code lengths; for `L = ∞` it holds trivially).

Deviation in the proof of `thm:EffectiveExponentNF`, step "Optimality": the thesis takes
`γ*(K^s_R) = ∞` from `thm:OptimalExponentNF` (i) / `thm:OptimalExponentNFTM` (i).  To avoid
assuming a part of the conclusion, the Lean proof obtains it from `γ_eff(K^s_R, D^s_R) = ∞`
and `thm:effexp_le_optexp`; only the compactness is taken from those theorems.
Everything else (`eq:NFEffectiveErrorOut`, `eq:NFExponentialBeatsPower`, the effective rate,
`eq:NFBoundaryTailDegree`, `eq:NFBoundaryDegreeToM`, `eq:NFEffectiveErrorBoundary`,
`eq:NFBoundaryEffLower`, `eq:NFBoundaryChain`, `eq:NFBoundaryOptContradiction`,
`eq:NFBoundaryOptUpper`, nonemptiness of the classes) is proved.
-/
import ThesisLean.NFTruncationBoundary
import ThesisLean.LargestAdmittedDegree
import ThesisLean.ExpBeatsPower
import ThesisLean.NFSingularValueBoundsTE
import ThesisLean.NFSingularValuesTM

open Filter Topology Finset
open scoped ENNReal

namespace Thesis

namespace EffectiveExponentNF

open NFTruncationBoundary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The near-field class does not depend on the value `σ 0`, which is not a singular value. -/
theorem nfClass_congr {σ σ' : ℕ → ℝ} (h : ∀ ℓ, 1 ≤ ℓ → σ' ℓ = σ ℓ) (u : Lam → H) :
    nfClass σ' u = nfClass σ u := by
  have hp : ∀ p : Lam, σ' p.1.1 = σ p.1.1 := fun p => h _ p.2.1
  simp only [nfClass, hp]

/-- The near-field class is nonempty: it contains `0` (all coefficients `x_{ℓm} = 0`). -/
theorem nfClass_nonempty (σ : ℕ → ℝ) (u : Lam → H) : (nfClass σ u).Nonempty :=
  ⟨0, fun _ => 0, by simp, by simp, by simp⟩

/-- `lem:NFTruncationError` with `L = L_M` of `lem:NFLargestDegree`: there is a polynomial `π`
(that of `eq:NFTruncationPolynomial`) such that, for every `M ≥ 4` and every bound `b` of the
singular values of degree `ℓ > L_M`, `ε^π_{K, D}(M) ≤ b`. -/
theorem effError_le_of_tail (σ : ℕ → ℝ) (hσ0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σ ℓ)
    (hlim : Tendsto σ atTop (𝓝 0)) (u : Lam → H) (hu : Orthonormal ℂ u) (e : ℕ ≃ Lam)
    (φ : ℕ → H) (hφ : IsNFDictionary u e φ) :
    ∃ π : Polynomial ℝ, ∀ M : ℕ, 4 ≤ M → ∀ b : ℝ,
      (∀ ℓ, largestDegree M < ℓ → σ ℓ ≤ b) → effError ℂ (nfClass σ u) φ π M ≤ ENNReal.ofReal b := by
  -- Replace the irrelevant value `σ 0` by `0`, so that all values are nonnegative.
  set σ' : ℕ → ℝ := fun ℓ => if ℓ = 0 then 0 else σ ℓ with hσ'
  have hσ'σ : ∀ ℓ, 1 ≤ ℓ → σ' ℓ = σ ℓ := fun ℓ hℓ => by simp [hσ', show ℓ ≠ 0 by omega]
  have hσ'0 : ∀ ℓ, 0 ≤ σ' ℓ := fun ℓ => by
    by_cases h : ℓ = 0
    · simp [hσ', h]
    · rw [hσ'σ ℓ (by omega)]; exact hσ0 ℓ (by omega)
  have hlim' : Tendsto σ' atTop (𝓝 0) :=
    hlim.congr' (eventually_atTop.mpr ⟨1, fun ℓ hℓ => (hσ'σ ℓ hℓ).symm⟩)
  rw [← nfClass_congr hσ'σ u]
  -- The largest singular value `σ_max` and the polynomial `π(M) = M + ⌈σ_max⌉`.
  obtain ⟨⟨σmax, hσmax⟩, -, -⟩ :=
    nfTruncationError σ' hσ'0 hlim' u hu e φ hφ 0 0 (by norm_num)
  refine ⟨truncPoly σmax, fun M hM b hb => ?_⟩
  -- `L_M (L_M + 2) ≤ M` by `lem:NFLargestDegree`.
  have hLM : largestDegree M * (largestDegree M + 2) ≤ M :=
    (largestAdmittedDegree M (by omega)).1.1.2
  obtain ⟨-, ⟨τ, hτ⟩, hbound⟩ := nfTruncationError σ' hσ'0 hlim' u hu e φ hφ _ M hLM
  refine (hbound σmax τ hσmax hτ).trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨ℓ, hℓ, rfl⟩ := hτ.1
  have hℓ' : largestDegree M < ℓ := hℓ
  rw [hσ'σ ℓ (by omega)]
  exact hb ℓ hℓ'

/-- `ofReal γ ≤ γ_eff(C, D)` as soon as `ε^π_{C,D}(M) ∈ O(M^(-γ))` for one polynomial `π`. -/
theorem le_effExp {C : Set H} {φ : ℕ → H} {γ : ℝ} (hγ : 0 ≤ γ) {π : Polynomial ℝ}
    (h : EffRate ℂ C φ π γ) : ENNReal.ofReal γ ≤ effExp ℂ C φ :=
  le_sSup ⟨γ, ⟨hγ, π, h⟩, rfl⟩

/-- Steps "Error Bound" and "Effective Rate" of the proof of `thm:EffectiveExponentNF`: if the
singular values are nonnegative and satisfy `σ_ℓ ≤ C q^ℓ` (`eq:NFGeometricDecay`) with
`0 < q < 1`, then `γ_eff(K, D) = ∞`. -/
theorem effExp_eq_top_of_geometric (σ : ℕ → ℝ) (hσ0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σ ℓ) {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 < q) (hq1 : q < 1) (hgeom : ∀ ℓ, 1 ≤ ℓ → σ ℓ ≤ C * q ^ ℓ)
    (u : Lam → H) (hu : Orthonormal ℂ u) (e : ℕ ≃ Lam) (φ : ℕ → H)
    (hφ : IsNFDictionary u e φ) :
    effExp ℂ (nfClass σ u) φ = ⊤ := by
  -- In particular `σ_ℓ → 0`, so `lem:NFTruncationError` applies.
  have hlim : Tendsto σ atTop (𝓝 0) := by
    have hCq : Tendsto (fun ℓ : ℕ => C * q ^ ℓ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCq ?_ ?_
    · exact eventually_atTop.mpr ⟨1, fun ℓ hℓ => hσ0 ℓ hℓ⟩
    · exact eventually_atTop.mpr ⟨1, fun ℓ hℓ => hgeom ℓ hℓ⟩
  obtain ⟨π, hπ⟩ := effError_le_of_tail σ hσ0 hlim u hu e φ hφ
  -- `eq:NFEffectiveErrorOut`: `ε^π(M) ≤ C q^(L_M + 1) ≤ C q^(√M / 2)` for `M ≥ 4`.
  have herr : ∀ M : ℕ, 4 ≤ M →
      effError ℂ (nfClass σ u) φ π M ≤ ENNReal.ofReal (C * q ^ ((1 / 2 : ℝ) * √(M : ℝ))) := by
    intro M hM
    refine hπ M hM _ fun ℓ hℓ => ?_
    obtain ⟨-, -, -, h4⟩ := largestAdmittedDegree M (by omega)
    obtain ⟨hlow1, hlow2⟩ := h4 hM
    have hexp : (1 / 2 : ℝ) * √(M : ℝ) ≤ (ℓ : ℝ) := by
      have : (largestDegree M : ℝ) + 1 ≤ ℓ := by exact_mod_cast hℓ
      linarith
    calc σ ℓ ≤ C * q ^ ℓ := hgeom ℓ (by omega)
      _ = C * q ^ (ℓ : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ C * q ^ ((1 / 2 : ℝ) * √(M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp) hC
  -- `eq:NFExponentialBeatsPower` and the effective rate: every `γ ≥ 0` is admitted.
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hlimγ := (expBeatsPower_nat hq0 hq1 (by norm_num : (0 : ℝ) < 1 / 2) (r : ℝ)).const_mul C
  rw [mul_zero] at hlimγ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlimγ.eventually (ge_mem_nhds zero_lt_one))
  have hrate : EffRate ℂ (nfClass σ u) φ π (r : ℝ) := by
    refine ⟨1, one_pos, max N 4, by positivity, fun M hM => ?_⟩
    have hNM : N ≤ M := by
      have : (N : ℝ) < M := lt_of_le_of_lt (by simp) hM
      exact_mod_cast this.le
    have h4M : 4 ≤ M := by
      have : (4 : ℝ) < M := lt_of_le_of_lt (by simp) hM
      exact_mod_cast this.le
    refine (herr M h4M).trans (ENNReal.ofReal_le_ofReal ?_)
    have hM0 : (0 : ℝ) < M := by positivity
    have hpow : 0 < (M : ℝ) ^ (r : ℝ) := Real.rpow_pos_of_pos hM0 _
    have h1 := hN M hNM
    have key : C * q ^ ((1 / 2 : ℝ) * √(M : ℝ)) * (M : ℝ) ^ (r : ℝ) ≤ 1 := by
      calc C * q ^ ((1 / 2 : ℝ) * √(M : ℝ)) * (M : ℝ) ^ (r : ℝ)
          = C * ((M : ℝ) ^ (r : ℝ) * q ^ ((1 / 2 : ℝ) * √(M : ℝ))) := by ring
        _ ≤ 1 := h1
    rw [one_mul, Real.rpow_neg hM0.le]
    calc C * q ^ ((1 / 2 : ℝ) * √(M : ℝ))
        = C * q ^ ((1 / 2 : ℝ) * √(M : ℝ)) * (M : ℝ) ^ (r : ℝ) * ((M : ℝ) ^ (r : ℝ))⁻¹ := by
          rw [mul_assoc _ ((M : ℝ) ^ (r : ℝ)), mul_inv_cancel₀ hpow.ne', mul_one]
      _ ≤ 1 * ((M : ℝ) ^ (r : ℝ))⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.mpr hpow.le)
      _ = ((M : ℝ) ^ (r : ℝ))⁻¹ := one_mul _
  simpa using le_effExp (C := nfClass σ u) (φ := φ) r.2 hrate

/-- The step of `eq:NFClassGeometric`: `(2ℓ+1) √(2ℓ+3) ≥ 3 √5`, so the bound of
`prop:NFSVBoundTE` is at most `A / (3√5) · ρ^ℓ`. -/
theorem te_geom_step (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A / ((2 * ℓ + 1) * √(2 * ℓ + 3)) * ρ ^ ℓ ≤ A / (3 * √5) * ρ ^ ℓ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hden : 3 * √5 ≤ (2 * (ℓ : ℝ) + 1) * √(2 * ℓ + 3) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (by linarith)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA (by positivity) hden)
    (pow_nonneg hρ ℓ)

/-- `eq:NFBoundaryPowers`: `(2ℓ+1) √(2ℓ+3) ≥ 2√2 ℓ^(3/2)`, so the bound of `prop:NFSVBoundTE`
with `R = a` is at most `c₂ ℓ^(-3/2)` with `c₂ = A / (2√2)` (upper bound of
`eq:NF_boundary_twosided`). -/
theorem te_boundary_step (A : ℝ) (hA : 0 ≤ A) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A / ((2 * ℓ + 1) * √(2 * ℓ + 3)) ≤ A / (2 * √2) / (ℓ : ℝ) ^ ((3 : ℝ) / 2) := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  rw [div_div, NFSVBoundsTE.rpow_three_halves _ hℓ0]
  have heq : 2 * √2 * ((ℓ : ℝ) * √ℓ) = (2 * ℓ) * √(2 * ℓ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hden : 2 * √2 * ((ℓ : ℝ) * √ℓ) ≤ (2 * ℓ + 1) * √(2 * ℓ + 3) := by
    rw [heq]
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (by linarith)
  exact div_le_div_of_nonneg_left hA (by positivity) hden

/-- The step of `eq:NFClassGeometricTM` with `q = √(a/R)`: `√(5a/(2(2ℓ+1))) ≤ √(5a/6)`,
`(kR)² + 2ℓ ≤ ((kR)² + 2) ℓ` and `ℓ q^ℓ ≤ B`, so the bound of `prop:NFSVBoundTM` is at most
`A B q^ℓ`. -/
theorem tm_geom_step (Z a x E q B : ℝ) (hZ : 0 ≤ Z) (ha : 0 ≤ a) (hx : 0 < x) (hE : 0 ≤ E)
    (hq : 0 ≤ q) (hB : ∀ n : ℕ, (n : ℝ) * q ^ n ≤ B) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Z * √(5 * a / (2 * (2 * ℓ + 1))) * (x ^ 2 + 2 * ℓ) * E / x * (q ^ 2) ^ ℓ ≤
      Z * √(5 * a / 6) * (x ^ 2 + 2) * E / x * B * q ^ ℓ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hs : √(5 * a / (2 * (2 * ℓ + 1))) ≤ √(5 * a / 6) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have ht : x ^ 2 + 2 * ℓ ≤ (x ^ 2 + 2) * ℓ := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hℓ1)]
  have hA : 0 ≤ Z * √(5 * a / 6) * (x ^ 2 + 2) * E / x := by positivity
  calc Z * √(5 * a / (2 * (2 * ℓ + 1))) * (x ^ 2 + 2 * ℓ) * E / x * (q ^ 2) ^ ℓ
      ≤ Z * √(5 * a / 6) * ((x ^ 2 + 2) * ℓ) * E / x * (q ^ 2) ^ ℓ := by gcongr
    _ = Z * √(5 * a / 6) * (x ^ 2 + 2) * E / x * ((ℓ : ℝ) * q ^ ℓ) * q ^ ℓ := by
        rw [← pow_mul, mul_comm 2 ℓ, pow_mul]
        ring
    _ ≤ Z * √(5 * a / 6) * (x ^ 2 + 2) * E / x * B * q ^ ℓ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB ℓ) hA) (pow_nonneg hq ℓ)

/-- Step "Optimality" of the proof of `thm:EffectiveExponentNF`: from `γ_eff = ∞`,
compactness and `thm:effexp_le_optexp`, `γ* = ∞` and the class is optimally representable. -/
theorem optimal_of_effExp_eq_top (σ : ℕ → ℝ) (u : Lam → H) (φ : ℕ → H)
    (hcompact : IsCompact (nfClass σ u))
    (heo : ∀ (C : Set H) (ψ : ℕ → H), C.Nonempty → IsCompact C → effExp ℂ C ψ ≤ optExp C)
    (htop : effExp ℂ (nfClass σ u) φ = ⊤) :
    effExp ℂ (nfClass σ u) φ = ⊤ ∧ optExp (nfClass σ u) = ⊤ ∧
      OptimallyRepresentable ℂ (nfClass σ u) φ := by
  have h := heo (nfClass σ u) φ (nfClass_nonempty σ u) hcompact
  rw [htop, top_le_iff] at h
  exact ⟨htop, h, nfClass_nonempty σ u, hcompact, htop.trans h.symm⟩

end EffectiveExponentNF

open NFTruncationBoundary EffectiveExponentNF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Theorem (Effective Best M-Term Approximation Rate of the Near Fields Outside the
Sources)**, `thm:EffectiveExponentNF` for `s = TE` (`eq:EffectiveExponentNF_out`): for
`R > a`, `γ_eff(K^TE_R, D^TE_R) = ∞ = γ*(K^TE_R)`, and `K^TE_R` is optimally representable by
`D^TE_R`.  Here `σ ℓ R` are the singular values `σ^TE_ℓ(R)` and `u` the left singular vectors
`u^TE_{ℓm}` on `S_R`. -/
theorem effectiveExponentNF_TE [CompleteSpace H] (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (k Z a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (σ : ℕ → ℝ → ℝ) (Mreg : ℕ → ℝ) (Mout : ℕ → ℝ → ℝ)
    (hσ : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → σ ℓ R = k ^ 2 * Z * Mreg ℓ * Mout ℓ R)
    (hMout_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → 0 ≤ Mout ℓ R)
    (hMout : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R →
      Mout ℓ R ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2)
    (hMreg_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → 0 ≤ Mreg ℓ)
    (hMreg_upper : ∀ (ℓ : ℕ), 1 ≤ ℓ →
      Mreg ℓ ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * (Nat.doubleFactorial (2 * ℓ + 1) : ℝ) ^ 2))
    (hZ : 0 < Z) (R : ℝ) (haR : a < R)
    (u : Lam → H) (hu : Orthonormal ℂ u) (e : ℕ ≃ Lam) (φ : ℕ → H)
    (hφ : IsNFDictionary u e φ)
    (hcompact : IsCompact (nfClass (fun ℓ => σ ℓ R) u))
    (heo : ∀ (C : Set H) (ψ : ℕ → H), C.Nonempty → IsCompact C → effExp ℂ C ψ ≤ optExp C) :
    effExp ℂ (nfClass (fun ℓ => σ ℓ R) u) φ = ⊤ ∧ optExp (nfClass (fun ℓ => σ ℓ R) u) = ⊤ ∧
      OptimallyRepresentable ℂ (nfClass (fun ℓ => σ ℓ R) u) φ := by
  have hR0 : 0 < R := ha.trans haR
  -- The singular values are nonnegative by `eq:NF_sv_product`.
  have hσ0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σ ℓ R := fun ℓ hℓ => by
    rw [hσ ℓ hℓ R haR.le]
    have := hMreg_nonneg ℓ hℓ
    have := hMout_nonneg ℓ hℓ R haR.le
    positivity
  -- `eq:NFClassGeometric` (`eq:NFGeometricDecay`) with `q = a/R` and
  -- `C = k Z a^(3/2) e^(2(kR)²) / (3√5)`, from `prop:NFSVBoundTE`.
  have hgeom : ∀ ℓ, 1 ≤ ℓ → σ ℓ R ≤
      k * Z * a ^ ((3 : ℝ) / 2) * Real.exp (2 * (k * R) ^ 2) / (3 * √5) * (a / R) ^ ℓ :=
    fun ℓ hℓ => (nfSVBoundTE j y hsum k Z a hk ha σ Mreg Mout hσ hMout_nonneg hMout
      hMreg_nonneg hMreg_upper hZ ℓ hℓ R haR.le).trans
      (te_geom_step _ _ (by positivity) (by positivity) ℓ hℓ)
  have htop := effExp_eq_top_of_geometric (fun ℓ => σ ℓ R) hσ0 (by positivity)
    (div_pos ha hR0) ((div_lt_one hR0).mpr haR) hgeom u hu e φ hφ
  exact optimal_of_effExp_eq_top _ u φ hcompact heo htop

/-- **Theorem (Effective Best M-Term Approximation Rate of the Near Fields Outside the
Sources)**, `thm:EffectiveExponentNF` for `s = TM` (`eq:EffectiveExponentNF_out`): for
`R > a`, `γ_eff(K^TM_R, D^TM_R) = ∞ = γ*(K^TM_R)`, and `K^TM_R` is optimally representable by
`D^TM_R`.  Here `σ ℓ` are the singular values `σ^TM_ℓ(R)`, `Nreg ℓ` the regular multipoles
`N^reg_ℓ`, `nNout ℓ` the norms `‖N^out_ℓ‖` on `S_R`, and `u` the left singular vectors
`u^TM_{ℓm}` on `S_R`. -/
theorem effectiveExponentNF_TM [CompleteSpace H] (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t)
        ((x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x) x)
    (a k Z R : ℝ) (ha : 0 < a) (hk : 0 < k) (hZ : 0 < Z) (haR : a < R)
    {E : Type*} [NormedAddCommGroup E] (Nreg : ℕ → E) (σ nNout : ℕ → ℝ)
    (hσ : ∀ ℓ, 1 ≤ ℓ → σ ℓ = k ^ 2 * Z * ‖Nreg ℓ‖ * nNout ℓ)
    (hNreg : ∀ ℓ, 1 ≤ ℓ → ‖Nreg ℓ‖ ^ 2 ≤ 5 / (2 * k ^ 2) *
      (k ^ (2 * ℓ) * a ^ (2 * ℓ + 1) / ((2 * ℓ + 1) * (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) ^ 2)))
    (hNout0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ nNout ℓ)
    (hNout : ∀ ℓ, 1 ≤ ℓ → nNout ℓ ^ 2 = 1 / k ^ 2 *
      (‖deriv (fun r : ℝ => (r : ℂ) * hankel1 j y ℓ (k * r)) R‖ ^ 2 +
        ℓ * (ℓ + 1) * ‖hankel1 j y ℓ (k * R)‖ ^ 2))
    (u : Lam → H) (hu : Orthonormal ℂ u) (e : ℕ ≃ Lam) (φ : ℕ → H)
    (hφ : IsNFDictionary u e φ)
    (hcompact : IsCompact (nfClass σ u))
    (heo : ∀ (C : Set H) (ψ : ℕ → H), C.Nonempty → IsCompact C → effExp ℂ C ψ ≤ optExp C) :
    effExp ℂ (nfClass σ u) φ = ⊤ ∧ optExp (nfClass σ u) = ⊤ ∧
      OptimallyRepresentable ℂ (nfClass σ u) φ := by
  have hR0 : 0 < R := ha.trans haR
  -- The singular values are nonnegative by `eq:NFSVProduct`.
  have hσ0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σ ℓ := fun ℓ hℓ => by
    rw [hσ ℓ hℓ]
    have := hNout0 ℓ hℓ
    positivity
  -- `eq:NFClassGeometricTM` with `q = √(a/R)` (any `q` with `a/R < q < 1` is allowed there),
  -- `θ = a/(Rq) = q` and `B = sup_ℓ ℓ θ^ℓ < ∞`.
  set q := √(a / R) with hq
  have hρ0 : 0 ≤ a / R := (div_pos ha hR0).le
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos ha hR0)
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos, one_pow]
    exact (div_lt_one hR0).mpr haR
  have hq2 : q ^ 2 = a / R := Real.sq_sqrt hρ0
  obtain ⟨B, hB⟩ := (tendsto_self_mul_const_pow_of_lt_one hq0.le hq1).bddAbove_range
  have hB' : ∀ n : ℕ, (n : ℝ) * q ^ n ≤ B := fun n => hB ⟨n, rfl⟩
  have hB0 : 0 ≤ B := by simpa using hB' 0
  have hgeom : ∀ ℓ, 1 ≤ ℓ → σ ℓ ≤
      Z * √(5 * a / 6) * ((k * R) ^ 2 + 2) * Real.exp (2 * (k * R) ^ 2) / (k * R) * B * q ^ ℓ :=
    fun ℓ hℓ => by
      have h := nfSVBoundTM j y hsum hrec a k Z R ha hk hZ haR.le ℓ hℓ (Nreg ℓ) (σ ℓ) (nNout ℓ)
        (hσ ℓ hℓ) (hNreg ℓ hℓ) (hNout0 ℓ hℓ) (hNout ℓ hℓ)
      rw [← hq2] at h
      exact h.trans (tm_geom_step Z a (k * R) _ q B hZ.le ha.le (mul_pos hk hR0)
        (Real.exp_pos _).le hq0.le hB' ℓ hℓ)
  have htop := effExp_eq_top_of_geometric σ hσ0 (by positivity) hq0 hq1 hgeom u hu e φ hφ
  exact optimal_of_effExp_eq_top σ u φ hcompact heo htop

/-- **Theorem (Effective Best M-Term Approximation Rate of the TE Near Fields on the Source
Boundary)**, `thm:EffectiveExponentNFBoundary` (`eq:EffectiveExponentNF_boundary`): for every
`η > 0`, `3/4 + η ≥ γ*(K^TE_a) ≥ γ_eff(K^TE_a, D^TE_a) ≥ 3/4`.  Here `σ ℓ a` are the singular
values `σ^TE_ℓ(a)` and `u` the left singular vectors `u^TE_{ℓm}` on `S_a`. -/
theorem effectiveExponentNFBoundaryBounds [CompleteSpace H] (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (k Z a : ℝ) (hk : 0 < k) (ha : 0 < a)
    (σ : ℕ → ℝ → ℝ) (Mreg : ℕ → ℝ) (Mout : ℕ → ℝ → ℝ)
    (hσ : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → σ ℓ R = k ^ 2 * Z * Mreg ℓ * Mout ℓ R)
    (hMout_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R → 0 ≤ Mout ℓ R)
    (hMout : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (R : ℝ), a ≤ R →
      Mout ℓ R ^ 2 = R ^ 2 * ‖hankel1 j y ℓ (k * R)‖ ^ 2)
    (hMreg_nonneg : ∀ (ℓ : ℕ), 1 ≤ ℓ → 0 ≤ Mreg ℓ)
    (hMreg_upper : ∀ (ℓ : ℕ), 1 ≤ ℓ →
      Mreg ℓ ^ 2 ≤ k ^ (2 * ℓ) * a ^ (2 * ℓ + 3) / ((2 * ℓ + 3) * (Nat.doubleFactorial (2 * ℓ + 1) : ℝ) ^ 2))
    (hZ : 0 < Z)
    (u : Lam → H) (hu : Orthonormal ℂ u) (e : ℕ ≃ Lam) (φ : ℕ → H)
    (hφ : IsNFDictionary u e φ)
    (hcompact : IsCompact (nfClass (fun ℓ => σ ℓ a) u))
    (heo : ∀ (C : Set H) (ψ : ℕ → H), C.Nonempty → IsCompact C → effExp ℂ C ψ ≤ optExp C)
    (hlower : ∃ c > 0, ∃ ε₁ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ n : ℕ,
      codeLength ε (nfClass (fun ℓ => σ ℓ a) u) = n → c * ε ^ (-(4 / 3 : ℝ)) ≤ n)
    (η : ℝ) (hη : 0 < η) :
    optExp (nfClass (fun ℓ => σ ℓ a) u) ≤ ENNReal.ofReal (3 / 4 + η) ∧
      effExp ℂ (nfClass (fun ℓ => σ ℓ a) u) φ ≤ optExp (nfClass (fun ℓ => σ ℓ a) u) ∧
      ENNReal.ofReal (3 / 4) ≤ effExp ℂ (nfClass (fun ℓ => σ ℓ a) u) φ := by
  set K := nfClass (fun ℓ => σ ℓ a) u with hK
  -- The singular values are nonnegative by `eq:NF_sv_product`.
  have hσ0 : ∀ ℓ, 1 ≤ ℓ → 0 ≤ σ ℓ a := fun ℓ hℓ => by
    rw [hσ ℓ hℓ a le_rfl]
    have := hMreg_nonneg ℓ hℓ
    have := hMout_nonneg ℓ hℓ a le_rfl
    positivity
  -- Step "Lower Bound on the Effective Best M-Term Approximation Rate".
  -- `eq:NFBoundaryUpper`: `σ^TE_ℓ(a) ≤ c₂ ℓ^(-3/2)` with `c₂ = k Z a^(3/2) e^(2(ka)²) / (2√2)`.
  set c₂ := k * Z * a ^ ((3 : ℝ) / 2) * Real.exp (2 * (k * a) ^ 2) / (2 * √2) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hbd : ∀ ℓ, 1 ≤ ℓ → σ ℓ a ≤ c₂ / (ℓ : ℝ) ^ ((3 : ℝ) / 2) := fun ℓ hℓ => by
    have h := nfSVBoundTE j y hsum k Z a hk ha σ Mreg Mout hσ hMout_nonneg hMout
      hMreg_nonneg hMreg_upper hZ ℓ hℓ a le_rfl
    rw [div_self ha.ne', one_pow, mul_one] at h
    exact h.trans (te_boundary_step _ (by positivity) ℓ hℓ)
  -- In particular `σ^TE_ℓ(a) → 0`, so `lem:NFTruncationError` applies.
  have hlim : Tendsto (fun ℓ => σ ℓ a) atTop (𝓝 0) := by
    have hdec : Tendsto (fun ℓ : ℕ => c₂ / (ℓ : ℝ) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec ?_ ?_
    · exact eventually_atTop.mpr ⟨1, fun ℓ hℓ => hσ0 ℓ hℓ⟩
    · exact eventually_atTop.mpr ⟨1, fun ℓ hℓ => hbd ℓ hℓ⟩
  obtain ⟨π, hπ⟩ := effError_le_of_tail (fun ℓ => σ ℓ a) hσ0 hlim u hu e φ hφ
  -- `eq:NFEffectiveErrorBoundary`: `ε^π(M) ≤ 2^(3/2) c₂ M^(-3/4)` for `M ≥ 4`.
  have hrate : EffRate ℂ K φ π (3 / 4) := by
    refine ⟨2 ^ ((3 : ℝ) / 2) * c₂, by positivity, 3, by norm_num, fun M hM => ?_⟩
    have h4 : 4 ≤ M := by
      have : (3 : ℝ) < M := hM
      have : 3 < M := by exact_mod_cast this
      omega
    obtain ⟨-, -, -, hlow⟩ := largestAdmittedDegree M (by omega)
    obtain ⟨hl1, hl2⟩ := hlow h4
    have hM0 : (0 : ℝ) < M := by positivity
    have hs : 0 < √(M : ℝ) / 2 := by positivity
    have hsL : √(M : ℝ) / 2 ≤ (largestDegree M : ℝ) + 1 := by linarith
    refine (hπ M h4 (c₂ / ((largestDegree M : ℝ) + 1) ^ ((3 : ℝ) / 2)) fun ℓ hℓ => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · -- `eq:NFBoundaryTailDegree`.
      have hℓ' : (largestDegree M : ℝ) + 1 ≤ ℓ := by exact_mod_cast hℓ
      exact (hbd ℓ (by omega)).trans (div_le_div_of_nonneg_left hc₂0.le (by positivity)
        (Real.rpow_le_rpow (by positivity) hℓ' (by norm_num)))
    · -- `eq:NFBoundaryDegreeToM`.
      have heq : (√(M : ℝ) / 2) ^ ((3 : ℝ) / 2) = (M : ℝ) ^ ((3 : ℝ) / 4) / 2 ^ ((3 : ℝ) / 2) := by
        rw [Real.div_rpow (Real.sqrt_nonneg _) (by norm_num), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hM0.le]
        norm_num
      have hMp : 0 < (M : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      have h2p : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      calc c₂ / ((largestDegree M : ℝ) + 1) ^ ((3 : ℝ) / 2)
          ≤ c₂ / (√(M : ℝ) / 2) ^ ((3 : ℝ) / 2) :=
            div_le_div_of_nonneg_left hc₂0.le (by positivity)
              (Real.rpow_le_rpow hs.le hsL (by norm_num))
        _ = 2 ^ ((3 : ℝ) / 2) * c₂ * (M : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [heq, Real.rpow_neg hM0.le]
            field_simp
  -- `eq:NFBoundaryEffLower`.
  have heff : ENNReal.ofReal (3 / 4) ≤ effExp ℂ K φ := le_effExp (by norm_num) hrate
  -- Step "Comparison with the Optimal Exponent": `thm:effexp_le_optexp` (`eq:NFBoundaryChain`).
  have heo' : effExp ℂ K φ ≤ optExp K := heo K φ (nfClass_nonempty _ u) hcompact
  -- Step "Upper Bound on the Optimal Exponent" (`eq:NFBoundaryOptContradiction`,
  -- `eq:NFBoundaryOptUpper`): no `γ ≥ 3/4 + η` has `L(ε, K) ∈ O(ε^(-1/γ))`.
  have hopt : optExp K ≤ ENNReal.ofReal (3 / 4 + η) := by
    obtain ⟨c, hc, ε₁, hε₁, hlo⟩ := hlower
    unfold optExp
    refine sSup_le ?_
    rintro _ ⟨γ, ⟨hγ0, K', hK', ε₀, hε₀, hrateγ⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hγ
    push Not at hγ
    -- The exponent `p = 4/3 - 1/γ` of `ε` in `eq:NFBoundaryOptContradiction` is positive.
    set p := 4 / 3 - 1 / γ with hp_def
    have hp : 0 < p := by
      have : 1 / γ < 1 / (3 / 4) := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      rw [hp_def]
      norm_num at this ⊢
      linarith
    -- `K' ε^p → 0` as `ε → 0+`.
    have hlim0 : Tendsto (fun ε : ℝ => K' * ε ^ p) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε ^ p) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
        simpa [Real.zero_rpow hp.ne'] using this
      simpa using (h0.mono_left nhdsWithin_le_nhds).const_mul K'
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ ∧ ε < ε₁ ∧ K' * ε ^ p < c := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₀, Ioo_mem_nhdsGT hε₁,
        hlim0.eventually (gt_mem_nhds hc)] with ε h0 h1 h2 h3
      exact ⟨h0, h1.2, h2.2, h3⟩
    obtain ⟨ε, hε0, hεε₀, hεε₁, hsmall⟩ := hev.exists
    obtain ⟨n, hn, hnle⟩ := hrateγ ε hε0 hεε₀
    -- `c ε^(-4/3) ≤ L(ε, K) ≤ K' ε^(-1/γ)`, hence `c ≤ K' ε^p`.
    have hchain : c * ε ^ (-(4 / 3 : ℝ)) ≤ K' * ε ^ (-1 / γ) := (hlo ε hε0 hεε₁ n hn).trans hnle
    have hsplit : ε ^ (-(4 / 3 : ℝ)) = ε ^ (-1 / γ) * (ε ^ p)⁻¹ := by
      rw [← Real.rpow_neg hε0.le, ← Real.rpow_add hε0, hp_def]
      congr 1
      ring
    have hpos1 : 0 < ε ^ (-1 / γ) := Real.rpow_pos_of_pos hε0 _
    have hpos2 : 0 < ε ^ p := Real.rpow_pos_of_pos hε0 _
    have h1 : c * (ε ^ p)⁻¹ ≤ K' := by
      have : c * (ε ^ p)⁻¹ * ε ^ (-1 / γ) ≤ K' * ε ^ (-1 / γ) := by
        calc c * (ε ^ p)⁻¹ * ε ^ (-1 / γ) = c * ε ^ (-(4 / 3 : ℝ)) := by rw [hsplit]; ring
          _ ≤ K' * ε ^ (-1 / γ) := hchain
      exact le_of_mul_le_mul_right this hpos1
    have h2 : c ≤ K' * ε ^ p := by
      calc c = c * (ε ^ p)⁻¹ * ε ^ p := by
            rw [mul_assoc, inv_mul_cancel₀ hpos2.ne', mul_one]
        _ ≤ K' * ε ^ p := mul_le_mul_of_nonneg_right h1 hpos2.le
    linarith
  exact ⟨hopt, heo', heff⟩

end Thesis
