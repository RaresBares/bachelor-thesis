/-
Common definitions for the Lean proofs of the thesis.

The spherical Bessel and Hankel functions are not part of Mathlib.  The Lean
files therefore treat them as arbitrary functions `j y : ℕ → ℝ → ℝ` and assume
exactly the formulas of Olver et al. (DLMF) that the thesis cites in the
corresponding proofs.  Everything else is proved.
-/
import Mathlib

open Nat Finset

namespace Thesis

/-- The coefficient `s_m(ℓ + 1/2)` of the sum formula of Olver et al. (10.49.17), (10.49.18):
`s_m(ℓ+1/2) = (2m)! (ℓ+m)! / (2^(2m) (m!)^2 (ℓ-m)!)`. -/
noncomputable def sCoeff (ℓ m : ℕ) : ℝ :=
  ((2 * m)! * (ℓ + m)! : ℝ) / (2 ^ (2 * m) * (m ! : ℝ) ^ 2 * ((ℓ - m)! : ℝ))

/-- The term of the power series of Olver et al. (10.53.1) of `j_ℓ(x) / x^ℓ` with index `n`. -/
noncomputable def besselTerm (ℓ : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  (-(x ^ 2 / 2)) ^ n / ((n ! : ℝ) * ((2 * ℓ + 2 * n + 1)‼ : ℝ))

end Thesis
