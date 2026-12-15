/-
Lemma (Number of Semi Axes of Bounded Degree), proofs/17_OptimalExponentNF.tex,
label `lem:NFClassDegreeSum`.

Let `p ∈ ℕ₀`.  Then the number of pairs `(ℓ, m) ∈ Λ` with `ℓ ≤ p` is
  `∑_{ℓ=1}^p (2ℓ+1) = (p+1)² - 1 = p (p+2)`,
where `Λ = {(ℓ, m) ∈ ℕ × ℤ : |m| ≤ ℓ}` (`eq:NFClassIndexSet`) with `ℕ = {1, 2, …}`.
-/
import Mathlib

open Finset

namespace Thesis

/-- The pairs `(ℓ, m) ∈ Λ` with `ℓ ≤ p`: a degree `1 ≤ ℓ ≤ p` together with an order
`m ∈ {-ℓ, …, ℓ}`. -/
def degreePairs (p : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  (Icc 1 p).sigma fun ℓ => Icc (-(ℓ : ℤ)) ℓ

/-- Membership in `degreePairs p` is `1 ≤ ℓ ≤ p` and `|m| ≤ ℓ`. -/
theorem mem_degreePairs (p ℓ : ℕ) (m : ℤ) :
    (⟨ℓ, m⟩ : Σ _ : ℕ, ℤ) ∈ degreePairs p ↔ (1 ≤ ℓ ∧ ℓ ≤ p) ∧ |m| ≤ ℓ := by
  simp [degreePairs, abs_le]

/-- The degree `ℓ` has `2ℓ+1` orders. -/
theorem card_orders (ℓ : ℕ) : (Icc (-(ℓ : ℤ)) ℓ).card = 2 * ℓ + 1 := by
  rw [Int.card_Icc]
  omega

/-- The sum of the first `p+1` odd numbers is `(p+1)²` (`eq:NFClassOddSum`), as a
telescoping sum of `(j+1)² - j²`. -/
theorem sum_odd (p : ℕ) : ∑ j ∈ range (p + 1), (2 * j + 1) = (p + 1) ^ 2 := by
  induction p with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- **Lemma (Number of Semi Axes of Bounded Degree)**, `lem:NFClassDegreeSum`
(`eq:NFClassDegreeSum`). -/
theorem degreeSum (p : ℕ) :
    (degreePairs p).card = ∑ ℓ ∈ Icc 1 p, (2 * ℓ + 1) ∧
      ∑ ℓ ∈ Icc 1 p, (2 * ℓ + 1) = (p + 1) ^ 2 - 1 ∧
      (p + 1) ^ 2 - 1 = p * (p + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Each degree `ℓ` contributes its `2ℓ+1` orders.
    rw [degreePairs, card_sigma]
    exact sum_congr rfl fun ℓ _ => card_orders ℓ
  · -- Omitting the term `1` for `j = 0` from `eq:NFClassOddSum`.
    have h := sum_odd p
    rw [sum_range_succ', mul_zero, zero_add] at h
    have hI : ∀ q : ℕ, ∑ ℓ ∈ Icc 1 q, (2 * ℓ + 1) = ∑ i ∈ range q, (2 * (i + 1) + 1) := by
      intro q
      induction q with
      | zero => simp
      | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    rw [hI]
    omega
  · -- `(p+1)² - 1 = p² + 2p = p (p+2)`.
    rw [show (p + 1) ^ 2 = p * (p + 2) + 1 by ring, Nat.add_sub_cancel]

end Thesis
