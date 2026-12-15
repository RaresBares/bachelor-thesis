/-
Lemma (Recurrence Relation for the Derivatives), proofs/09_SingularValueBoundsFF.tex,
label `lem:BesselRecurrence`.

Let `(f_ℓ)_{ℓ ∈ ℕ₀}` be one of the sequences `(j_ℓ)`, `(h_ℓ^(1))` and `(h_ℓ^(2))`, let
`ℓ ∈ ℕ`, and let `x ∈ ℝ_{>0}`.  Then
  `f_ℓ'(x) = f_{ℓ-1}(x) - (ℓ+1)/x f_ℓ(x)`                       (`eq:BesselRecurrence`)
and
  `(x f_ℓ)'(x) = x f_{ℓ-1}(x) - ℓ f_ℓ(x)`.                      (`eq:xf_derivative`)

The first identity is Olver et al. (10.51.2), which the thesis cites; the Lean statement
assumes it for an arbitrary sequence `f : ℕ → ℝ → ℂ` of complex-valued functions of a real
variable (which covers the three real or complex sequences of the lemma) and proves the
second identity from it by the product rule, as in the thesis.
-/
import Mathlib

open Complex

namespace Thesis

/-- **Lemma (Recurrence Relation for the Derivatives)**, `lem:BesselRecurrence`:
from `eq:BesselRecurrence` at `x > 0` follows `eq:xf_derivative` at `x`. -/
theorem besselRecurrence (f : ℕ → ℝ → ℂ) (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) (x : ℝ) (hx : 0 < x)
    (hrec : HasDerivAt (f ℓ) (f (ℓ - 1) x - ((ℓ : ℂ) + 1) / (x : ℂ) * f ℓ x) x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * f ℓ t) ((x : ℂ) * f (ℓ - 1) x - (ℓ : ℂ) * f ℓ x) x := by
  -- The product rule `(x f_ℓ)' = f_ℓ + x f_ℓ'`.
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hprod := hid.mul hrec
  convert hprod using 1
  -- Inserting `eq:BesselRecurrence`: `f_ℓ + x (f_{ℓ-1} - (ℓ+1)/x f_ℓ) = x f_{ℓ-1} - ℓ f_ℓ`.
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  field_simp
  ring

end Thesis
