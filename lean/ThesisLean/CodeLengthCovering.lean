/-
Lemmas of proofs/08_EllipsoidEntropy.tex relating the minimax code length
(`def:CodeLength`) to the covering number (`def:CoveringNumber`).

Lemma (Upper Bound on the Code Length), label `lem:CodeLengthUpper`.
Let `C ⊆ H` be nonempty and compact, and let `ε > 0`.  Then
  `L(ε, C) ≤ max {1, ⌈log N(ε; C)⌉}`.

Lemma (Lower Bound on the Code Length), label `lem:CodeLengthLower`.
Let `C ⊆ H` be nonempty and compact, and let `ε > 0`.  Then
  `log N(2ε; C) ≤ L(ε, C)`.

The logarithm is to base `2`.  The space `H` is an arbitrary seminormed additive group; the
proofs use only the triangle inequality.  Compactness enters the thesis proofs only through
the finiteness of `N(ε; C)` and of `L(ε, C)`, so the Lean statements assume these finite
values instead of compactness; `ε > 0` is not needed.
-/
import ThesisLean.CodeLength

open scoped ENNReal

namespace Thesis

variable {H : Type*} [SeminormedAddCommGroup H]

/-! ### Covering number (`def:CoveringNumber`) -/

/-- A finite set `s ⊆ C` is an `ε`-covering of `C` (`eq:EpsilonCovering`):
every `f ∈ C` has distance at most `ε` from an element of `s`. -/
def IsCovering (ε : ℝ) (C : Set H) (s : Finset H) : Prop :=
  (↑s ⊆ C) ∧ ∀ f ∈ C, ∃ c ∈ s, ‖f - c‖ ≤ ε

/-- The covering number `N(ε; C)` (`eq:CoveringNumberDefinition`): the smallest number of
elements of an `ε`-covering of `C`, and `⊤ = ∞` if there is no `ε`-covering. -/
noncomputable def coveringNumber (ε : ℝ) (C : Set H) : ℕ∞ :=
  sInf ((fun s : Finset H => (s.card : ℕ∞)) '' {s | IsCovering ε C s})

theorem coveringNumber_le {ε : ℝ} {C : Set H} {s : Finset H} (h : IsCovering ε C s) :
    coveringNumber ε C ≤ s.card :=
  sInf_le ⟨s, h, rfl⟩

/-- A finite covering number is attained by an `ε`-covering. -/
theorem exists_covering_of_coveringNumber_eq {ε : ℝ} {C : Set H} {K : ℕ}
    (hK : coveringNumber ε C = K) : ∃ s : Finset H, IsCovering ε C s ∧ s.card = K := by
  have hne : ((fun s : Finset H => (s.card : ℕ∞)) '' {s | IsCovering ε C s}).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [coveringNumber, hc, sInf_empty] at hK
    exact ENat.top_ne_natCast K hK
  obtain ⟨s, hs, he⟩ := csInf_mem hne
  refine ⟨s, hs, ?_⟩
  have : (s.card : ℕ∞) = K := he.trans hK
  exact_mod_cast this

/-! ### Lemma `lem:CodeLengthUpper` -/

/-- `⌈log₂ K⌉ = clog₂ K` for natural numbers `K`, so `Nat.clog 2 K` is the rounded-up
logarithm `⌈log N(ε; C)⌉` of the thesis. -/
theorem ceil_logb_two_natCast (K : ℕ) : ⌈Real.logb 2 (K : ℝ)⌉ = (Nat.clog 2 K : ℤ) := by
  have h := Real.ceil_logb_natCast (b := 2) (r := (K : ℝ)) (Nat.cast_nonneg K)
  rw [Nat.cast_ofNat] at h
  rw [h, Int.clog_natCast]

/-- **Lemma (Upper Bound on the Code Length)**, `lem:CodeLengthUpper`:
if `C` is nonempty and `N(ε; C) = K` is finite, then `L(ε, C) ≤ max {1, ⌈log₂ K⌉}`,
where `⌈log₂ K⌉ = Nat.clog 2 K` by `ceil_logb_two_natCast`.

The proof is that of the thesis: an injective map `b` from the `K` centers of an
`ε`-covering into the `2^ℓ ≥ K` binary strings of length `ℓ`, the encoder `E(f) = b(c_f)`
for a center `c_f` with `‖f - c_f‖ ≤ ε`, and the decoder `D(b(c)) = c`. -/
theorem codeLengthUpper {ε : ℝ} {C : Set H} (hC : C.Nonempty) {K : ℕ}
    (hK : coveringNumber ε C = K) :
    codeLength ε C ≤ ((max 1 (Nat.clog 2 K) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨s, ⟨hsC, hcov⟩, hcard⟩ := exists_covering_of_coveringNumber_eq hK
  set ℓ := max 1 (Nat.clog 2 K) with hℓ
  -- `2^ℓ ≥ K`, so there is an injective map from the centers into the binary strings.
  have hKℓ : K ≤ 2 ^ ℓ :=
    (Nat.le_pow_clog one_lt_two K).trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hcardle : Fintype.card s ≤ Fintype.card (Fin ℓ → Bool) := by
    simp [Fintype.card_coe, hcard, hKℓ]
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le hcardle
  -- For every `f ∈ C`, a center `c_f ∈ s` with `‖f - c_f‖ ≤ ε` (`eq:EpsilonCovering`).
  have hc : ∀ f : C, ∃ c : s, ‖(f : H) - c‖ ≤ ε := fun f => by
    obtain ⟨c, hcs, hfc⟩ := hcov f f.2
    exact ⟨⟨c, hcs⟩, hfc⟩
  choose c hcf using hc
  -- `s` is nonempty, since `C` is nonempty.
  have : Nonempty s := ⟨c ⟨hC.some, hC.some_mem⟩⟩
  let E : C → Fin ℓ → Bool := fun f => b (c f)
  let D : (Fin ℓ → Bool) → H := fun t => ((Function.invFun (⇑b) t : s) : H)
  have hach : AchievesError ε C ℓ := by
    refine ⟨E, D, fun f => ?_⟩
    have hDE : D (E f) = c f := by
      simp only [D, E]
      rw [Function.leftInverse_invFun b.injective (c f)]
    rw [hDE, norm_sub_rev]
    exact hcf f
  exact codeLength_le (le_max_left _ _) hach

/-! ### Lemma `lem:CodeLengthLower` -/

/-- **Lemma (Lower Bound on the Code Length)**, `lem:CodeLengthLower`, before taking the
logarithm: if `L(ε, C) = ℓ` is finite, then `N(2ε; C) ≤ 2^ℓ`.

The proof is that of the thesis: for every value `d` of `D ∘ E` on `C`, choose `c ∈ C` with
`D(E(c)) = d`; every `f ∈ C` with `D(E(f)) = d` satisfies `‖f - c‖ ≤ ‖f - d‖ + ‖d - c‖ ≤ 2ε`,
and there are at most `2^ℓ` such values.  Here the values are indexed by the binary strings
`E(f)`, which gives the same centers. -/
theorem coveringNumber_two_mul_le {ε : ℝ} {C : Set H} {ℓ : ℕ} (hℓ : codeLength ε C = ℓ) :
    coveringNumber (2 * ε) C ≤ ((2 ^ ℓ : ℕ) : ℕ∞) := by
  classical
  obtain ⟨m, hm, -, E, D, hED⟩ := exists_of_codeLength_ne_top (hℓ ▸ ENat.natCast_ne_top ℓ)
  have hmℓ : m = ℓ := by exact_mod_cast hm.symm.trans hℓ
  subst hmℓ
  -- The binary strings that the encoder attains, and one element of `C` for each of them.
  let T := {t : Fin m → Bool // ∃ f : C, E f = t}
  have hpre : ∀ t : T, ∃ f : C, E f = t.1 := fun t => t.2
  choose g hg using hpre
  let s : Finset H := Finset.univ.image fun t : T => (g t : H)
  have hcov : IsCovering (2 * ε) C s := by
    refine ⟨?_, fun f hf => ?_⟩
    · intro x hx
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
      exact (g t).2
    · let t : T := ⟨E ⟨f, hf⟩, ⟨f, hf⟩, rfl⟩
      refine ⟨g t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩
      -- `f` and `g t` have the same binary string, hence the same decoded value `d`.
      have hgt : E (g t) = E ⟨f, hf⟩ := hg t
      calc ‖f - (g t : H)‖
          = ‖(f - D (E ⟨f, hf⟩)) + (D (E (g t)) - g t)‖ := by rw [hgt]; congr 1; abel
        _ ≤ ‖f - D (E ⟨f, hf⟩)‖ + ‖D (E (g t)) - g t‖ := norm_add_le _ _
        _ ≤ ε + ε := by
            gcongr
            · rw [norm_sub_rev]; exact hED ⟨f, hf⟩
            · exact hED (g t)
        _ = 2 * ε := by ring
  -- At most `2^m` binary strings of length `m`.
  have hcard : s.card ≤ 2 ^ m := by
    calc s.card ≤ (Finset.univ : Finset T).card := Finset.card_image_le
      _ = Fintype.card T := Finset.card_univ
      _ ≤ Fintype.card (Fin m → Bool) := Fintype.card_subtype_le _
      _ = 2 ^ m := by simp
  exact (coveringNumber_le hcov).trans (by exact_mod_cast hcard)

/-- **Lemma (Lower Bound on the Code Length)**, `lem:CodeLengthLower`
(`eq:CodeLengthLower`): if `L(ε, C) = ℓ` and `N(2ε; C) = K` are finite and `C` is
nonempty, then `log₂ K ≤ ℓ`. -/
theorem codeLengthLower {ε : ℝ} {C : Set H} (hC : C.Nonempty) {ℓ K : ℕ}
    (hℓ : codeLength ε C = ℓ) (hK : coveringNumber (2 * ε) C = K) :
    Real.logb 2 (K : ℝ) ≤ ℓ := by
  have hle := coveringNumber_two_mul_le hℓ
  rw [hK] at hle
  have hKle : (K : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast hle
  -- `K ≥ 1`, since a covering of the nonempty set `C` is nonempty.
  have hKpos : 0 < (K : ℝ) := by
    obtain ⟨s, ⟨-, hcov⟩, hcard⟩ := exists_covering_of_coveringNumber_eq hK
    obtain ⟨c, hcs, -⟩ := hcov hC.some hC.some_mem
    have : 0 < s.card := Finset.card_pos.mpr ⟨c, hcs⟩
    rw [hcard] at this
    exact_mod_cast this
  rw [Real.logb_le_iff_le_rpow one_lt_two hKpos, Real.rpow_natCast]
  exact hKle

end Thesis
