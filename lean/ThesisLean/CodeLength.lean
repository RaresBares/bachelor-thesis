/-
Lemmas of the chapter "Description Complexity", proofs/25_ExponentCombinedClasses.tex,
with the minimax code length and the optimal exponent of proofs/08_EllipsoidEntropy.tex,
label `def:CodeLength`, and the sum of two sets, label `def:SumOfSets`.

Lemma (Monotonicity of the Code Length), label `lem:CodeLengthMonotone`.
Let `C' ⊆ C ⊆ H` be nonempty.  Then, for every `ε > 0`,
  `L(ε, C') ≤ L(ε, C)`,
where both sides may be infinite, and the optimal exponents satisfy `γ*(C) ≤ γ*(C')`.

Lemma (Code Length of a Union), label `lem:CodeLengthUnion`.
Let `C₁, C₂ ⊆ H` be nonempty, and let `ε > 0` be such that `L(ε, C₁)` and `L(ε, C₂)`
are finite.  Then
  `L(ε, C₁ ∪ C₂) ≤ 1 + max (L(ε, C₁), L(ε, C₂))`.

Lemma (Code Length of a Sum), label `lem:CodeLengthSum`.
Let `C₁, C₂ ⊆ H` be nonempty, and let `ε > 0` be such that `L(ε/2, C₁)` and `L(ε/2, C₂)`
are finite.  Then the sum `C₁ + C₂` satisfies
  `L(ε, C₁ + C₂) ≤ L(ε/2, C₁) + L(ε/2, C₂)`.

Lemma (Optimal Exponent of Combined Classes), label `lem:ExponentCombinedClasses`.
Let `C₁, C₂ ⊆ H` be nonempty and compact, and let `a = γ*(C₁)` and `b = γ*(C₂)`.
  (i)  `γ*(C₁ ∪ C₂) = min (a, b)`.
  (ii) If `0 ∈ C₁` and `0 ∈ C₂`, then `γ*(C₁ + C₂) = min (a, b)`.

The space `H` is an arbitrary seminormed additive group (a Hilbert space is a special case);
the proofs use only the triangle inequality.  The statements below hold without the
assumptions "nonempty", "compact", "ε > 0" and "finite", so these assumptions are omitted:
if a code length on the right-hand side is infinite, the bounds hold in `ℕ∞` trivially.
-/
import Mathlib

open scoped Pointwise ENNReal

namespace Thesis

variable {H : Type*} [SeminormedAddCommGroup H]

/-! ### Minimax code length and optimal exponent (`def:CodeLength`) -/

/-- A pair of a binary encoder `E : C → {0,1}^ℓ` and a binary decoder `D : {0,1}^ℓ → H` of
length `ℓ` achieves uniform error `ε` over `C`.  The condition `∀ f ∈ C, ‖D (E f) - f‖ ≤ ε`
is equivalent to the condition `sup_{f ∈ C} ‖D (E f) - f‖ ≤ ε` of the thesis. -/
def AchievesError (ε : ℝ) (C : Set H) (ℓ : ℕ) : Prop :=
  ∃ (E : C → Fin ℓ → Bool) (D : (Fin ℓ → Bool) → H), ∀ f : C, ‖D (E f) - f‖ ≤ ε

/-- The minimax code length `L(ε, C)`: the smallest `ℓ ∈ ℕ = {1, 2, …}` for which a pair of
length `ℓ` achieves uniform error `ε` over `C`, and `⊤ = ∞` if there is no such `ℓ`
(`sInf ∅ = ⊤` in `ℕ∞`). -/
noncomputable def codeLength (ε : ℝ) (C : Set H) : ℕ∞ :=
  sInf ((fun ℓ : ℕ => (ℓ : ℕ∞)) '' {ℓ | 1 ≤ ℓ ∧ AchievesError ε C ℓ})

/-- The condition `L(ε, C) ∈ O(ε^(-1/γ))` as `ε → 0` (`def:asymptotic_notation`): there exist
`K, ε₀ > 0` such that, for all `0 < ε < ε₀`, the code length `L(ε, C)` is finite and at most
`K ε^(-1/γ)`.  Infinite code lengths are excluded, as in the thesis. -/
def HasRate (C : Set H) (γ : ℝ) : Prop :=
  ∃ K > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∃ n : ℕ, codeLength ε C = n ∧ (n : ℝ) ≤ K * ε ^ (-1 / γ)

/-- The optimal exponent `γ*(C) = sup {γ > 0 : L(ε, C) ∈ O(ε^(-1/γ))}`, taken in `[0, ∞]`,
so that it may be infinite.  The supremum of the empty set is `0`, the bottom element. -/
noncomputable def optExp (C : Set H) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {γ : ℝ | 0 < γ ∧ HasRate C γ})

/-! ### Basic facts -/

theorem codeLength_le {ε : ℝ} {C : Set H} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h : AchievesError ε C ℓ) :
    codeLength ε C ≤ ℓ :=
  sInf_le ⟨ℓ, ⟨h1, h⟩, rfl⟩

/-- A finite code length is attained by a pair of encoder and decoder. -/
theorem exists_of_codeLength_ne_top {ε : ℝ} {C : Set H} (h : codeLength ε C ≠ ⊤) :
    ∃ ℓ : ℕ, codeLength ε C = ℓ ∧ 1 ≤ ℓ ∧ AchievesError ε C ℓ := by
  have hne : ((fun ℓ : ℕ => (ℓ : ℕ∞)) '' {ℓ | 1 ≤ ℓ ∧ AchievesError ε C ℓ}).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    exact h (by rw [codeLength, hc, sInf_empty])
  obtain ⟨ℓ, hℓ, he⟩ := csInf_mem hne
  exact ⟨ℓ, he.symm, hℓ⟩

/-- A code length bounded by a natural number is a natural number. -/
theorem exists_eq_of_codeLength_le {ε : ℝ} {C : Set H} {n : ℕ} (h : codeLength ε C ≤ n) :
    ∃ m : ℕ, codeLength ε C = m ∧ m ≤ n := by
  obtain ⟨m, hm, -, -⟩ := exists_of_codeLength_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  rw [hm, Nat.cast_le] at h
  exact ⟨m, hm, h⟩

/-- The restriction of an encoder of `C` to `C' ⊆ C` is an encoder of `C'`. -/
theorem AchievesError.mono {ε : ℝ} {C' C : Set H} (hsub : C' ⊆ C) {ℓ : ℕ}
    (h : AchievesError ε C ℓ) : AchievesError ε C' ℓ := by
  obtain ⟨E, D, hED⟩ := h
  exact ⟨fun f => E ⟨f, hsub f.2⟩, D, fun f => hED ⟨f, hsub f.2⟩⟩

theorem codeLength_mono {C' C : Set H} (hsub : C' ⊆ C) (ε : ℝ) :
    codeLength ε C' ≤ codeLength ε C :=
  sInf_le_sInf (Set.image_mono fun _ hℓ => ⟨hℓ.1, hℓ.2.mono hsub⟩)

theorem HasRate.mono {C' C : Set H} (hsub : C' ⊆ C) {γ : ℝ} (h : HasRate C γ) :
    HasRate C' γ := by
  obtain ⟨K, hK, ε₀, hε₀, hb⟩ := h
  refine ⟨K, hK, ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨n, hn, hnK⟩ := hb ε hε hεε
  obtain ⟨m, hm, hmn⟩ := exists_eq_of_codeLength_le (hn ▸ codeLength_mono hsub ε)
  exact ⟨m, hm, le_trans (by exact_mod_cast hmn) hnK⟩

theorem optExp_mono {C' C : Set H} (hsub : C' ⊆ C) : optExp C ≤ optExp C' :=
  sSup_le_sSup (Set.image_mono fun _ hγ => ⟨hγ.1, hγ.2.mono hsub⟩)

/-! ### Lemma `lem:CodeLengthMonotone` -/

/-- **Lemma (Monotonicity of the Code Length)**, `lem:CodeLengthMonotone`:
for `C' ⊆ C`, `L(ε, C') ≤ L(ε, C)` for every `ε` (both sides may be `⊤`),
and `γ*(C) ≤ γ*(C')`. -/
theorem codeLengthMonotone {C' C : Set H} (hsub : C' ⊆ C) :
    (∀ ε : ℝ, codeLength ε C' ≤ codeLength ε C) ∧ optExp C ≤ optExp C' :=
  ⟨codeLength_mono hsub, optExp_mono hsub⟩

/-! ### Lemma `lem:CodeLengthUnion` -/

/-- Pad a binary string of length `k ≤ m` with zeros (`false`) to length `m`. -/
def padBits {k m : ℕ} (_ : k ≤ m) (s : Fin k → Bool) : Fin m → Bool :=
  fun i => if h : (i : ℕ) < k then s ⟨i, h⟩ else false

/-- The first `k ≤ m` entries of a binary string of length `m`. -/
def cutBits {k m : ℕ} (hk : k ≤ m) (t : Fin m → Bool) : Fin k → Bool :=
  fun j => t ⟨j, lt_of_lt_of_le j.2 hk⟩

theorem cutBits_padBits {k m : ℕ} (hk : k ≤ m) (s : Fin k → Bool) :
    cutBits hk (padBits hk s) = s := by
  funext j
  simp [cutBits, padBits]

/-- **Lemma (Code Length of a Union)**, `lem:CodeLengthUnion`:
`L(ε, C₁ ∪ C₂) ≤ 1 + max (L(ε, C₁), L(ε, C₂))`.  The thesis assumes that the two code lengths
are finite; otherwise the right-hand side is `⊤` and the bound is trivial. -/
theorem codeLengthUnion (ε : ℝ) (C₁ C₂ : Set H) :
    codeLength ε (C₁ ∪ C₂) ≤ 1 + max (codeLength ε C₁) (codeLength ε C₂) := by
  by_cases h₁ : codeLength ε C₁ = ⊤
  · simp [h₁]
  by_cases h₂ : codeLength ε C₂ = ⊤
  · simp [h₂]
  obtain ⟨ℓ₁, hℓ₁, -, E₁, D₁, hD₁⟩ := exists_of_codeLength_ne_top h₁
  obtain ⟨ℓ₂, hℓ₂, -, E₂, D₂, hD₂⟩ := exists_of_codeLength_ne_top h₂
  have hm₁ : ℓ₁ ≤ max ℓ₁ ℓ₂ := le_max_left _ _
  have hm₂ : ℓ₂ ≤ max ℓ₁ ℓ₂ := le_max_right _ _
  classical
  -- The first entry indicates the set, the next entries are the string of its encoder.
  let E : (C₁ ∪ C₂ : Set H) → Fin (max ℓ₁ ℓ₂ + 1) → Bool := fun f =>
    if hf : (f : H) ∈ C₁ then Fin.cons false (padBits hm₁ (E₁ ⟨f, hf⟩))
    else Fin.cons true (padBits hm₂ (E₂ ⟨f, f.2.resolve_left hf⟩))
  let D : (Fin (max ℓ₁ ℓ₂ + 1) → Bool) → H := fun t =>
    if t 0 then D₂ (cutBits hm₂ (Fin.tail t)) else D₁ (cutBits hm₁ (Fin.tail t))
  have hach : AchievesError ε (C₁ ∪ C₂) (max ℓ₁ ℓ₂ + 1) := by
    refine ⟨E, D, fun f => ?_⟩
    by_cases hf : (f : H) ∈ C₁
    · have hDE : D (E f) = D₁ (E₁ ⟨f, hf⟩) := by simp [D, E, hf, cutBits_padBits]
      rw [hDE]
      exact hD₁ _
    · have hDE : D (E f) = D₂ (E₂ ⟨f, f.2.resolve_left hf⟩) := by
        simp [D, E, hf, cutBits_padBits]
      rw [hDE]
      exact hD₂ _
  calc codeLength ε (C₁ ∪ C₂) ≤ ((max ℓ₁ ℓ₂ + 1 : ℕ) : ℕ∞) := codeLength_le (by omega) hach
    _ = 1 + max (codeLength ε C₁) (codeLength ε C₂) := by
      rw [hℓ₁, hℓ₂]; push_cast; exact add_comm _ _

/-! ### Lemma `lem:CodeLengthSum` -/

/-- **Remark (Summands in the Sum)**, `rem:SumContainsSummands`: if `0 ∈ C₂`, then
`C₁ ⊆ C₁ + C₂`, and if `0 ∈ C₁`, then `C₂ ⊆ C₁ + C₂`.  The sum `C₁ + C₂` of `def:SumOfSets`
is the pointwise sum `{f₁ + f₂ : f₁ ∈ C₁, f₂ ∈ C₂}` of Mathlib. -/
theorem sumContainsSummands {C₁ C₂ : Set H} :
    ((0 : H) ∈ C₂ → C₁ ⊆ C₁ + C₂) ∧ ((0 : H) ∈ C₁ → C₂ ⊆ C₁ + C₂) :=
  ⟨fun h f hf => ⟨f, hf, 0, h, add_zero f⟩, fun h f hf => ⟨0, h, f, hf, zero_add f⟩⟩

/-- **Lemma (Code Length of a Sum)**, `lem:CodeLengthSum`:
`L(ε, C₁ + C₂) ≤ L(ε/2, C₁) + L(ε/2, C₂)`.  The thesis assumes that the two code lengths on
the right are finite; otherwise the right-hand side is `⊤` and the bound is trivial. -/
theorem codeLengthSum (ε : ℝ) (C₁ C₂ : Set H) :
    codeLength ε (C₁ + C₂) ≤ codeLength (ε / 2) C₁ + codeLength (ε / 2) C₂ := by
  by_cases h₁ : codeLength (ε / 2) C₁ = ⊤
  · simp [h₁]
  by_cases h₂ : codeLength (ε / 2) C₂ = ⊤
  · simp [h₂]
  obtain ⟨ℓ₁, hℓ₁, h1₁, E₁, D₁, hD₁⟩ := exists_of_codeLength_ne_top h₁
  obtain ⟨ℓ₂, hℓ₂, -, E₂, D₂, hD₂⟩ := exists_of_codeLength_ne_top h₂
  -- A choice of a decomposition `f = f₁ + f₂` for every element of the sum.
  have hdec : ∀ f : (C₁ + C₂ : Set H), ∃ p : C₁ × C₂, (p.1 : H) + p.2 = f := fun f => by
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp f.2
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  choose p hp using hdec
  -- The encoder concatenates the two strings, the decoder adds the two decoded elements.
  let E : (C₁ + C₂ : Set H) → Fin (ℓ₁ + ℓ₂) → Bool := fun f =>
    Fin.append (E₁ (p f).1) (E₂ (p f).2)
  let D : (Fin (ℓ₁ + ℓ₂) → Bool) → H := fun t =>
    D₁ (fun i => t (Fin.castAdd ℓ₂ i)) + D₂ (fun j => t (Fin.natAdd ℓ₁ j))
  have hach : AchievesError ε (C₁ + C₂) (ℓ₁ + ℓ₂) := by
    refine ⟨E, D, fun f => ?_⟩
    have hDE : D (E f) = D₁ (E₁ (p f).1) + D₂ (E₂ (p f).2) := by simp [D, E]
    rw [hDE, ← hp f]
    calc ‖D₁ (E₁ (p f).1) + D₂ (E₂ (p f).2) - ((p f).1 + (p f).2 : H)‖
        = ‖(D₁ (E₁ (p f).1) - (p f).1) + (D₂ (E₂ (p f).2) - (p f).2)‖ := by
          congr 1; abel
      _ ≤ ‖D₁ (E₁ (p f).1) - (p f).1‖ + ‖D₂ (E₂ (p f).2) - (p f).2‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hD₁ _) (hD₂ _)
      _ = ε := by ring
  calc codeLength ε (C₁ + C₂) ≤ ((ℓ₁ + ℓ₂ : ℕ) : ℕ∞) := codeLength_le (by omega) hach
    _ = codeLength (ε / 2) C₁ + codeLength (ε / 2) C₂ := by rw [hℓ₁, hℓ₂]; push_cast; rfl

/-! ### Lemma `lem:ExponentCombinedClasses` -/

/-- A rate with exponent `γ'` gives every smaller rate `0 < γ ≤ γ'`, because
`ε^(-1/γ') ≤ ε^(-1/γ)` for `0 < ε < 1`. -/
theorem HasRate.anti {C : Set H} {γ γ' : ℝ} (hγ : 0 < γ) (hγγ' : γ ≤ γ') (h : HasRate C γ') :
    HasRate C γ := by
  obtain ⟨K, hK, ε₀, hε₀, hb⟩ := h
  refine ⟨K, hK, min ε₀ 1, lt_min hε₀ one_pos, fun ε hε hεε => ?_⟩
  obtain ⟨n, hn, hnK⟩ := hb ε hε (lt_of_lt_of_le hεε (min_le_left _ _))
  refine ⟨n, hn, hnK.trans ?_⟩
  have hexp : -1 / γ ≤ -1 / γ' := by
    have : 1 / γ' ≤ 1 / γ := one_div_le_one_div_of_le hγ hγγ'
    rw [neg_div, neg_div]; linarith
  have hpow : ε ^ (-1 / γ') ≤ ε ^ (-1 / γ) :=
    Real.rpow_le_rpow_of_exponent_ge hε (lt_of_lt_of_le hεε (min_le_right _ _)).le hexp
  exact mul_le_mul_of_nonneg_left hpow hK.le

/-- The rate `γ` of `C₁` and `C₂` is a rate of the union (proof of
`lem:ExponentCombinedClasses`, step "Code Length of the Union"). -/
theorem HasRate.union {C₁ C₂ : Set H} {γ : ℝ} (hγ : 0 < γ) (h₁ : HasRate C₁ γ)
    (h₂ : HasRate C₂ γ) : HasRate (C₁ ∪ C₂) γ := by
  obtain ⟨K₁, hK₁, ε₁, hε₁, hb₁⟩ := h₁
  obtain ⟨K₂, hK₂, ε₂, hε₂, hb₂⟩ := h₂
  refine ⟨1 + max K₁ K₂, by positivity, min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos,
    fun ε hε hεε => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε (min_le_right _ _)
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hεε ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₂ : ε < ε₂ := lt_of_lt_of_le hεε ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨n₁, hn₁, hK₁'⟩ := hb₁ ε hε hεε₁
  obtain ⟨n₂, hn₂, hK₂'⟩ := hb₂ ε hε hεε₂
  have hle : codeLength ε (C₁ ∪ C₂) ≤ ((1 + max n₁ n₂ : ℕ) : ℕ∞) := by
    have := codeLengthUnion ε C₁ C₂
    rw [hn₁, hn₂] at this
    push_cast
    exact this
  obtain ⟨m, hm, hmn⟩ := exists_eq_of_codeLength_le hle
  refine ⟨m, hm, ?_⟩
  set x := ε ^ (-1 / γ)
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le
    (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hm' : (m : ℝ) ≤ 1 + max (n₁ : ℝ) n₂ := by exact_mod_cast hmn
  have hmax : max (n₁ : ℝ) n₂ ≤ max K₁ K₂ * x :=
    max_le (hK₁'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (hK₂'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  nlinarith

/-- The rate `γ` of `C₁` and `C₂` is a rate of the sum (proof of
`lem:ExponentCombinedClasses`, step "Code Length of the Sum"). -/
theorem HasRate.add {C₁ C₂ : Set H} {γ : ℝ} (h₁ : HasRate C₁ γ) (h₂ : HasRate C₂ γ) :
    HasRate (C₁ + C₂) γ := by
  obtain ⟨K₁, hK₁, ε₁, hε₁, hb₁⟩ := h₁
  obtain ⟨K₂, hK₂, ε₂, hε₂, hb₂⟩ := h₂
  refine ⟨(K₁ + K₂) / 2 ^ (-1 / γ), by positivity, min ε₁ ε₂, lt_min hε₁ hε₂,
    fun ε hε hεε => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨n₁, hn₁, hK₁'⟩ := hb₁ (ε / 2) hε2 (by linarith [min_le_left ε₁ ε₂])
  obtain ⟨n₂, hn₂, hK₂'⟩ := hb₂ (ε / 2) hε2 (by linarith [min_le_right ε₁ ε₂])
  have hle : codeLength ε (C₁ + C₂) ≤ ((n₁ + n₂ : ℕ) : ℕ∞) := by
    have := codeLengthSum ε C₁ C₂
    rw [hn₁, hn₂] at this
    push_cast
    exact this
  obtain ⟨m, hm, hmn⟩ := exists_eq_of_codeLength_le hle
  refine ⟨m, hm, ?_⟩
  have hdiv : (ε / 2) ^ (-1 / γ) = ε ^ (-1 / γ) / 2 ^ (-1 / γ) :=
    Real.div_rpow hε.le (by norm_num) _
  rw [hdiv] at hK₁' hK₂'
  have hm' : (m : ℝ) ≤ n₁ + n₂ := by exact_mod_cast hmn
  calc (m : ℝ) ≤ n₁ + n₂ := hm'
    _ ≤ K₁ * (ε ^ (-1 / γ) / 2 ^ (-1 / γ)) + K₂ * (ε ^ (-1 / γ) / 2 ^ (-1 / γ)) :=
      add_le_add hK₁' hK₂'
    _ = (K₁ + K₂) / 2 ^ (-1 / γ) * ε ^ (-1 / γ) := by ring

theorem le_optExp {C : Set H} {γ : ℝ} (hγ : 0 < γ) (h : HasRate C γ) :
    ENNReal.ofReal γ ≤ optExp C :=
  le_sSup ⟨γ, ⟨hγ, h⟩, rfl⟩

theorem exists_hasRate_of_lt_optExp {C : Set H} {c : ℝ≥0∞} (hc : c < optExp C) :
    ∃ γ : ℝ, 0 < γ ∧ HasRate C γ ∧ c < ENNReal.ofReal γ := by
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hlt⟩ := lt_sSup_iff.mp hc
  exact ⟨γ, hγ.1, hγ.2, hlt⟩

/-- Lower bound `γ*(C) ≥ min (γ*(C₁), γ*(C₂))` whenever every common rate of `C₁` and `C₂`
is a rate of `C` (proof of `lem:ExponentCombinedClasses`, step "Lower Bound").  If
`min (γ*(C₁), γ*(C₂)) = 0`, the bound is trivial. -/
theorem min_optExp_le {C₁ C₂ C : Set H}
    (hcomb : ∀ γ : ℝ, 0 < γ → HasRate C₁ γ → HasRate C₂ γ → HasRate C γ) :
    min (optExp C₁) (optExp C₂) ≤ optExp C := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨γ₁, hγ₁, hr₁, hc₁⟩ := exists_hasRate_of_lt_optExp (lt_of_lt_of_le hc (min_le_left _ _))
  obtain ⟨γ₂, hγ₂, hr₂, hc₂⟩ := exists_hasRate_of_lt_optExp (lt_of_lt_of_le hc (min_le_right _ _))
  have hγ : 0 < min γ₁ γ₂ := lt_min hγ₁ hγ₂
  have hcγ : c < ENNReal.ofReal (min γ₁ γ₂) := by
    rcases le_total γ₁ γ₂ with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  exact lt_of_lt_of_le hcγ (le_optExp hγ (hcomb _ hγ (hr₁.anti hγ (min_le_left _ _))
    (hr₂.anti hγ (min_le_right _ _))))

/-- **Lemma (Optimal Exponent of Combined Classes)**, `lem:ExponentCombinedClasses`:
(i) `γ*(C₁ ∪ C₂) = min (γ*(C₁), γ*(C₂))`, and
(ii) if `0 ∈ C₁` and `0 ∈ C₂`, then `γ*(C₁ + C₂) = min (γ*(C₁), γ*(C₂))`.
The thesis assumes `C₁` and `C₂` nonempty and compact; the proof needs neither. -/
theorem exponentCombinedClasses (C₁ C₂ : Set H) :
    optExp (C₁ ∪ C₂) = min (optExp C₁) (optExp C₂) ∧
      ((0 : H) ∈ C₁ → (0 : H) ∈ C₂ → optExp (C₁ + C₂) = min (optExp C₁) (optExp C₂)) := by
  refine ⟨le_antisymm ?_ ?_, fun h0₁ h0₂ => le_antisymm ?_ ?_⟩
  · -- Upper bound by `lem:CodeLengthMonotone`.
    exact le_min (codeLengthMonotone Set.subset_union_left).2
      (codeLengthMonotone Set.subset_union_right).2
  · exact min_optExp_le fun γ hγ h₁ h₂ => h₁.union hγ h₂
  · -- Upper bound by `lem:CodeLengthMonotone` and `rem:SumContainsSummands`.
    exact le_min (codeLengthMonotone (sumContainsSummands.1 h0₂)).2
      (codeLengthMonotone (sumContainsSummands.2 h0₁)).2
  · exact min_optExp_le fun _ _ h₁ h₂ => h₁.add h₂

end Thesis
