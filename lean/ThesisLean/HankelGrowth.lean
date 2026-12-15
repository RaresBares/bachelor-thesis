/-
Lemma (Growth of the Spherical Hankel Functions in the Degree),
proofs/11b_NearFieldCrashCourse.tex, label `lem:HankelGrowth`.

Let `x ∈ ℝ_{>0}` and `ℓ ∈ ℕ`.  Then
  `|h_ℓ^(1)(x)|² = j_ℓ(x)² + y_ℓ(x)² = ∑_{n=0}^ℓ s_n(ℓ+1/2) / x^(2n+2)`,
  `s_n(ℓ+1/2) = (2n)! (ℓ+n)! / (2^(2n) (n!)² (ℓ-n)!)`,
and
  `|h_{ℓ+1}^(1)(x)| > |h_ℓ^(1)(x)|`.

As in `ThesisLean/HankelBounds.lean`, `j y : ℕ → ℝ → ℝ` are arbitrary real functions and the
proof assumes exactly the sum formula of Olver et al. (10.49.17), (10.49.18) that the thesis
proof cites.  The statement holds for every `ℓ ∈ ℕ₀`.
-/
import ThesisLean.HankelBounds

open Nat Finset

namespace Thesis

/-- Every coefficient `s_n(ℓ+1/2)` is positive. -/
theorem sCoeff_pos (ℓ n : ℕ) : 0 < sCoeff ℓ n := by
  unfold sCoeff
  positivity

/-- No coefficient decreases when `ℓ` is replaced by `ℓ+1`:
`s_n(ℓ+1/2) ≤ s_n(ℓ+3/2)` for `n ≤ ℓ`, because `(ℓ+n)!/(ℓ-n)! ≤ (ℓ+1+n)!/(ℓ+1-n)!`,
that is, `(ℓ+n)! (ℓ+1-n)! ≤ (ℓ+1+n)! (ℓ-n)!`, which reduces to `ℓ+1-n ≤ ℓ+1+n`. -/
theorem sCoeff_le_succ (ℓ n : ℕ) (hn : n ≤ ℓ) : sCoeff ℓ n ≤ sCoeff (ℓ + 1) n := by
  -- The two factorial identities `(ℓ+1+n)! = (ℓ+1+n) (ℓ+n)!` and
  -- `(ℓ+1-n)! = (ℓ+1-n) (ℓ-n)!`.
  have h1 : ((ℓ + 1 + n)! : ℝ) = (ℓ + 1 + n : ℝ) * ((ℓ + n)! : ℝ) := by
    rw [show ℓ + 1 + n = (ℓ + n) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have h2 : ((ℓ + 1 - n)! : ℝ) = ((ℓ + 1 - n : ℕ) : ℝ) * ((ℓ - n)! : ℝ) := by
    rw [show ℓ + 1 - n = (ℓ - n) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have h3 : ((ℓ + 1 - n : ℕ) : ℝ) ≤ ℓ + 1 + n := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hpos : (0 : ℝ) < ((ℓ + 1 - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ + 1 - n)
  unfold sCoeff
  rw [h1, h2]
  have hA : (0 : ℝ) < (2 * n)! := by positivity
  have hB : (0 : ℝ) < (ℓ + n)! := by positivity
  have hC : (0 : ℝ) < 2 ^ (2 * n) * (n ! : ℝ) ^ 2 := by positivity
  have hD : (0 : ℝ) < (ℓ - n)! := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : ((2 * n)! : ℝ) * (ℓ + n)! * (2 ^ (2 * n) * (n ! : ℝ) ^ 2 * (ℓ - n)!) *
      ((ℓ + 1 - n : ℕ) : ℝ) ≤
      ((2 * n)! : ℝ) * (ℓ + n)! * (2 ^ (2 * n) * (n ! : ℝ) ^ 2 * (ℓ - n)!) * (ℓ + 1 + n) := by
    gcongr
  nlinarith [key]

/-- The sum `∑_{n=0}^ℓ s_n(ℓ+1/2) / x^(2n+2)` increases strictly with `ℓ`: no term decreases,
and the sum for `ℓ+1` has the additional positive term `n = ℓ+1`. -/
theorem hankelSum_lt (ℓ : ℕ) (x : ℝ) (hx : 0 < x) :
    ∑ n ∈ range (ℓ + 1), sCoeff ℓ n / x ^ (2 * n + 2) <
      ∑ n ∈ range (ℓ + 2), sCoeff (ℓ + 1) n / x ^ (2 * n + 2) := by
  rw [sum_range_succ (fun n => sCoeff (ℓ + 1) n / x ^ (2 * n + 2)) (ℓ + 1)]
  have hle : ∑ n ∈ range (ℓ + 1), sCoeff ℓ n / x ^ (2 * n + 2) ≤
      ∑ n ∈ range (ℓ + 1), sCoeff (ℓ + 1) n / x ^ (2 * n + 2) := by
    apply sum_le_sum
    intro n hn
    have : n ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hn)
    gcongr
    exact sCoeff_le_succ ℓ n this
  have hlast : 0 < sCoeff (ℓ + 1) (ℓ + 1) / x ^ (2 * (ℓ + 1) + 2) := by
    have := sCoeff_pos (ℓ + 1) (ℓ + 1)
    positivity
  linarith

/-- **Lemma (Growth of the Spherical Hankel Functions in the Degree)**, `lem:HankelGrowth`
(`eq:NFIntroHankelModulus`, `eq:HankelGrowth`). -/
theorem hankelGrowth (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ n ∈ range (ℓ + 1), sCoeff ℓ n / x ^ (2 * n + 2))
    (ℓ : ℕ) (x : ℝ) (hx : 0 < x) :
    (‖hankel1 j y ℓ x‖ ^ 2 = j ℓ x ^ 2 + y ℓ x ^ 2 ∧
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ n ∈ range (ℓ + 1), sCoeff ℓ n / x ^ (2 * n + 2)) ∧
      ‖hankel1 j y ℓ x‖ < ‖hankel1 j y (ℓ + 1) x‖ := by
  refine ⟨⟨norm_hankel1_sq j y ℓ x, hsum ℓ x hx⟩, ?_⟩
  have hsq : ‖hankel1 j y ℓ x‖ ^ 2 < ‖hankel1 j y (ℓ + 1) x‖ ^ 2 := by
    rw [norm_hankel1_sq, norm_hankel1_sq, hsum ℓ x hx, hsum (ℓ + 1) x hx]
    exact hankelSum_lt ℓ x hx
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

end Thesis
