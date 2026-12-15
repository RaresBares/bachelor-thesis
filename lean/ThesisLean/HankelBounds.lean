/-
Lemma (Bounds for Spherical Hankel Functions), proofs/09_SingularValueBoundsFF.tex,
label `lem:HankelBounds`.

Let `x ∈ ℝ_{>0}`.  Then the following two bounds hold.
(i)  For every `ℓ ∈ ℕ₀`,
       `(2ℓ-1)!! / x^(ℓ+1) ≤ |h_ℓ^(1)(x)| = |h_ℓ^(2)(x)| ≤ e^(2x²) (2ℓ-1)!! / x^(ℓ+1)`.
(ii) For every `ℓ ∈ ℕ`,
       `|(x h_ℓ^(1))'(x)| ≤ (x² + ℓ) e^(2x²) (2ℓ-1)!! / x^(ℓ+1)`.

The spherical Hankel functions are `h_ℓ^(1) = j_ℓ + i y_ℓ` and `h_ℓ^(2) = j_ℓ - i y_ℓ`
(`eq:hankel` of `def:bessel_hankel`), where `j y : ℕ → ℝ → ℝ` are arbitrary real functions.
The proof assumes exactly the facts that the thesis proof cites:
* the sum formula of Olver et al. (10.49.17), (10.49.18),
  `j_ℓ(x)² + y_ℓ(x)² = ∑_{m=0}^ℓ s_m(ℓ+1/2) / x^(2m+2)` for `x > 0`;
* the recurrence `eq:xf_derivative` of Lemma (Recurrence Relation for the Derivatives),
  label `lem:BesselRecurrence`, for `h^(1)`:
  `(x h_ℓ^(1))'(x) = x h_{ℓ-1}^(1)(x) - ℓ h_ℓ^(1)(x)` for `ℓ ≥ 1`, `x > 0`.
The double factorial `(2ℓ-1)!!` is `(2 * ℓ - 1)‼` in `ℕ`; for `ℓ = 0` this is `0‼ = 1 = (-1)!!`.
-/
import ThesisLean.Common

open Nat Finset Complex

namespace Thesis

/-- The spherical Hankel function of the first kind, `h_ℓ^(1)(x) = j_ℓ(x) + i y_ℓ(x)`. -/
noncomputable def hankel1 (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (x : ℝ) : ℂ :=
  (j ℓ x : ℂ) + I * (y ℓ x : ℂ)

/-- The spherical Hankel function of the second kind, `h_ℓ^(2)(x) = j_ℓ(x) - i y_ℓ(x)`. -/
noncomputable def hankel2 (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (x : ℝ) : ℂ :=
  (j ℓ x : ℂ) - I * (y ℓ x : ℂ)

/-- `|h_ℓ^(1)(x)|² = j_ℓ(x)² + y_ℓ(x)²` (`eq:HankelBoundsModulus`). -/
theorem norm_hankel1_sq (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (x : ℝ) :
    ‖hankel1 j y ℓ x‖ ^ 2 = j ℓ x ^ 2 + y ℓ x ^ 2 := by
  rw [Complex.sq_norm, hankel1, mul_comm, Complex.normSq_add_mul_I]

/-- `|h_ℓ^(1)(x)| = |h_ℓ^(2)(x)|`, since the two values are complex conjugates. -/
theorem norm_hankel1_eq_norm_hankel2 (j y : ℕ → ℝ → ℝ) (ℓ : ℕ) (x : ℝ) :
    ‖hankel1 j y ℓ x‖ = ‖hankel2 j y ℓ x‖ := by
  have : hankel2 j y ℓ x = (starRingEnd ℂ) (hankel1 j y ℓ x) := by
    simp [hankel1, hankel2, Complex.conj_ofReal, sub_eq_add_neg]
  rw [this, Complex.norm_conj]

/-- `(2ℓ)! = 2^ℓ ℓ! (2ℓ-1)!!`. -/
theorem factorial_two_mul_eq (ℓ : ℕ) : (2 * ℓ)! = 2 ^ ℓ * ℓ ! * (2 * ℓ - 1)‼ := by
  rcases ℓ with _ | k
  · simp
  · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- The last coefficient: `s_ℓ(ℓ+1/2) = ((2ℓ-1)!!)²` (`eq:HankelBoundsLastTerm`). -/
theorem sCoeff_self (ℓ : ℕ) : sCoeff ℓ ℓ = (((2 * ℓ - 1)‼ : ℕ) : ℝ) ^ 2 := by
  have h := factorial_two_mul_eq ℓ
  have h' : ((2 * ℓ)! : ℝ) = 2 ^ ℓ * (ℓ ! : ℝ) * ((2 * ℓ - 1)‼ : ℝ) := by exact_mod_cast h
  have hf : (ℓ ! : ℝ) ≠ 0 := by positivity
  rw [sCoeff, show ℓ + ℓ = 2 * ℓ by ring, Nat.sub_self, Nat.factorial_zero, h']
  field_simp
  ring

/-- The factor bounds `eq:HankelFactorBounds`, combined and cleared of denominators:
`(2m)! (ℓ+m)! (ℓ!)² ≤ ((2ℓ)!)² (m!)²` for `m ≤ ℓ`. -/
theorem factorial_ineq (m ℓ : ℕ) (h : m ≤ ℓ) :
    (2 * m)! * (ℓ + m)! * (ℓ !) ^ 2 ≤ ((2 * ℓ)!) ^ 2 * (m !) ^ 2 := by
  set d := ℓ - m with hd
  -- `ℓ!/m!` is a product of `ℓ - m` factors that are at most `ℓ`.
  have hF : ℓ ! = m ! * ℓ.descFactorial d := by
    have := Nat.factorial_mul_descFactorial (show d ≤ ℓ by omega)
    rw [show ℓ - d = m by omega] at this
    exact this.symm
  have hFd : ℓ.descFactorial d ≤ ℓ ^ d := Nat.descFactorial_le_pow _ _
  -- `(2ℓ)!/(ℓ+m)!` is a product of `ℓ - m` factors that are at least `ℓ`.
  have hE : (2 * ℓ)! = (ℓ + m)! * (2 * ℓ).descFactorial d := by
    have := Nat.factorial_mul_descFactorial (show d ≤ 2 * ℓ by omega)
    rw [show 2 * ℓ - d = ℓ + m by omega] at this
    exact this.symm
  have hEd : ℓ ^ d ≤ (2 * ℓ).descFactorial d :=
    le_trans (Nat.pow_le_pow_left (by omega) d) (Nat.pow_sub_le_descFactorial _ _)
  have hA : (2 * m)! ≤ (ℓ + m)! := Nat.factorial_le (by omega)
  have hE2 : (2 * m)! * ℓ ^ d ≤ (2 * ℓ)! := hE ▸ Nat.mul_le_mul hA hEd
  have hE3 : (ℓ + m)! * ℓ ^ d ≤ (2 * ℓ)! := hE ▸ Nat.mul_le_mul_left _ hEd
  calc (2 * m)! * (ℓ + m)! * (ℓ !) ^ 2
      = (2 * m)! * (ℓ + m)! * (m !) ^ 2 * (ℓ.descFactorial d) ^ 2 := by rw [hF]; ring
    _ ≤ (2 * m)! * (ℓ + m)! * (m !) ^ 2 * (ℓ ^ d) ^ 2 := by gcongr
    _ = ((2 * m)! * ℓ ^ d) * ((ℓ + m)! * ℓ ^ d) * (m !) ^ 2 := by ring
    _ ≤ (2 * ℓ)! * (2 * ℓ)! * (m !) ^ 2 := by gcongr
    _ = ((2 * ℓ)!) ^ 2 * (m !) ^ 2 := by ring

/-- The term bound `eq:HankelQuotientBound`: for `m ≤ ℓ`,
`s_m(ℓ+1/2) / x^(2m+2) ≤ s_ℓ(ℓ+1/2) / x^(2ℓ+2) · (4x²)^(ℓ-m) / (ℓ-m)!`. -/
theorem term_le (ℓ m : ℕ) (h : m ≤ ℓ) (x : ℝ) (hx : 0 < x) :
    sCoeff ℓ m / x ^ (2 * m + 2) ≤
      sCoeff ℓ ℓ / x ^ (2 * ℓ + 2) * ((4 * x ^ 2) ^ (ℓ - m) / ((ℓ - m)! : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hsub : m + d - m = d := by omega
  have key : ((2 * m)! * (m + d + m)! * ((m + d)!) ^ 2 : ℝ) ≤
      (((2 * (m + d))!) ^ 2 * (m !) ^ 2 : ℝ) := by
    exact_mod_cast factorial_ineq m (m + d) h
  set K : ℝ := 1 / (2 ^ (2 * m) * (m ! : ℝ) ^ 2 * ((m + d)! : ℝ) ^ 2 * (d ! : ℝ) *
    x ^ (2 * m + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  have hmd : ((m + d)! : ℝ) ≠ 0 := by positivity
  have hdf : (d ! : ℝ) ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.ne'
  have hL : sCoeff (m + d) m / x ^ (2 * m + 2) =
      ((2 * m)! * (m + d + m)! * ((m + d)!) ^ 2 : ℝ) * K := by
    rw [hK, sCoeff, hsub]
    field_simp
  have hR : sCoeff (m + d) (m + d) / x ^ (2 * (m + d) + 2) *
      ((4 * x ^ 2) ^ (m + d - m) / ((m + d - m)! : ℝ)) =
      (((2 * (m + d))!) ^ 2 * (m !) ^ 2 : ℝ) * K := by
    rw [hK, sCoeff, hsub, Nat.sub_self, Nat.factorial_zero,
      show m + d + (m + d) = 2 * (m + d) by ring, mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← pow_mul]
    field_simp
    ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right key hK0

/-- The squared bounds `eq:HankelLowerSquared` and `eq:HankelUpperSquared`. -/
theorem sum_bounds (ℓ : ℕ) (x : ℝ) (hx : 0 < x) :
    (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)) ^ 2 ≤
        ∑ m ∈ range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2) ∧
      ∑ m ∈ range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2) ≤
        (Real.exp (2 * x ^ 2) * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)) ^ 2 := by
  have hlast : sCoeff ℓ ℓ / x ^ (2 * ℓ + 2) = (((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)) ^ 2 := by
    rw [sCoeff_self, div_pow, ← pow_mul]
    ring_nf
  have hnn : ∀ m ∈ range (ℓ + 1), 0 ≤ sCoeff ℓ m / x ^ (2 * m + 2) := by
    intro m _
    unfold sCoeff
    positivity
  constructor
  · -- Lower bound: keep only the term with `m = ℓ`.
    rw [← hlast]
    exact Finset.single_le_sum hnn (Finset.self_mem_range_succ ℓ)
  · -- Upper bound: term bound, reflection, and the exponential series of `4x²`.
    have h4 : (0 : ℝ) ≤ 4 * x ^ 2 := by positivity
    calc ∑ m ∈ range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2)
        ≤ ∑ m ∈ range (ℓ + 1), sCoeff ℓ ℓ / x ^ (2 * ℓ + 2) *
            ((4 * x ^ 2) ^ (ℓ - m) / ((ℓ - m)! : ℝ)) := by
          apply Finset.sum_le_sum
          intro m hm
          exact term_le ℓ m (by simpa [Nat.lt_succ_iff] using hm) x hx
      _ = sCoeff ℓ ℓ / x ^ (2 * ℓ + 2) *
            ∑ m ∈ range (ℓ + 1), (4 * x ^ 2) ^ m / (m ! : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          have := Finset.sum_range_reflect (fun k => (4 * x ^ 2) ^ k / (k ! : ℝ)) (ℓ + 1)
          simpa using this
      _ ≤ sCoeff ℓ ℓ / x ^ (2 * ℓ + 2) * Real.exp (4 * x ^ 2) := by
          gcongr
          · exact hnn ℓ (Finset.self_mem_range_succ ℓ)
          · exact Real.sum_le_exp_of_nonneg h4 _
      _ = (Real.exp (2 * x ^ 2) * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1)) ^ 2 := by
          rw [hlast, show 4 * x ^ 2 = 2 * x ^ 2 + 2 * x ^ 2 by ring, Real.exp_add]
          ring

/-- Part (i) of `lem:HankelBounds` (`eq:HankelBound`). -/
theorem hankelBounds (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (ℓ : ℕ) (x : ℝ) (hx : 0 < x) :
    ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1) ≤ ‖hankel1 j y ℓ x‖ ∧
      ‖hankel1 j y ℓ x‖ = ‖hankel2 j y ℓ x‖ ∧
      ‖hankel1 j y ℓ x‖ ≤ Real.exp (2 * x ^ 2) * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1) := by
  obtain ⟨hlo, hup⟩ := sum_bounds ℓ x hx
  rw [← hsum ℓ x hx, ← norm_hankel1_sq] at hlo hup
  refine ⟨?_, norm_hankel1_eq_norm_hankel2 j y ℓ x, ?_⟩
  · exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hlo
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hup

/-- `(2ℓ-3)!! ≤ (2ℓ-1)!!` for `ℓ ≥ 1` (from `eq:DoubleFactorialStepDown`). -/
theorem doubleFactorial_step_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2 * (ℓ - 1) - 1)‼ ≤ (2 * ℓ - 1)‼ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  rcases k with _ | k
  · simp
  · rw [show 2 * (1 + (k + 1)) - 1 = (2 * (1 + (k + 1) - 1) - 1) + 2 by omega,
      Nat.doubleFactorial_add_two]
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- Part (ii) of `lem:HankelBounds` (`eq:HankelDerivBound`). -/
theorem hankelDerivBound (j y : ℕ → ℝ → ℝ)
    (hsum : ∀ (ℓ : ℕ) (x : ℝ), 0 < x →
      j ℓ x ^ 2 + y ℓ x ^ 2 = ∑ m ∈ Finset.range (ℓ + 1), sCoeff ℓ m / x ^ (2 * m + 2))
    (hrec : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (x : ℝ), 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t)
        ((x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x) x)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : ℝ) (hx : 0 < x) :
    ‖deriv (fun t : ℝ => (t : ℂ) * hankel1 j y ℓ t) x‖ ≤
      (x ^ 2 + ℓ) * Real.exp (2 * x ^ 2) * ((2 * ℓ - 1)‼ : ℝ) / x ^ (ℓ + 1) := by
  rw [(hrec ℓ hℓ x hx).deriv]
  set E := Real.exp (2 * x ^ 2)
  set D : ℝ := ((2 * ℓ - 1)‼ : ℝ)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- Triangle inequality (`eq:HankelDerivTriangle`).
  have htri : ‖(x : ℂ) * hankel1 j y (ℓ - 1) x - (ℓ : ℂ) * hankel1 j y ℓ x‖ ≤
      x * ‖hankel1 j y (ℓ - 1) x‖ + ℓ * ‖hankel1 j y ℓ x‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hx.le]
  -- First term (`eq:HankelDerivFirstTerm`), with `(2ℓ-3)!! ≤ (2ℓ-1)!!`.
  have h1 : x * ‖hankel1 j y (ℓ - 1) x‖ ≤ x ^ 2 * E * D / x ^ (ℓ + 1) := by
    have hb := (hankelBounds j y hsum (ℓ - 1) x hx).2.2
    have hD : ((2 * (ℓ - 1) - 1)‼ : ℝ) ≤ D := by
      show (((2 * (ℓ - 1) - 1)‼ : ℕ) : ℝ) ≤ (((2 * ℓ - 1)‼ : ℕ) : ℝ)
      exact_mod_cast doubleFactorial_step_le ℓ hℓ
    rw [show ℓ - 1 + 1 = ℓ by omega] at hb
    calc x * ‖hankel1 j y (ℓ - 1) x‖
        ≤ x * (E * ((2 * (ℓ - 1) - 1)‼ : ℝ) / x ^ ℓ) := by gcongr
      _ ≤ x * (E * D / x ^ ℓ) := by gcongr
      _ = x ^ 2 * E * D / x ^ (ℓ + 1) := by
          field_simp
          ring
  -- Second term (`eq:HankelDerivSecondTerm`).
  have h2 : (ℓ : ℝ) * ‖hankel1 j y ℓ x‖ ≤ ℓ * (E * D / x ^ (ℓ + 1)) := by
    gcongr
    exact (hankelBounds j y hsum ℓ x hx).2.2
  calc _ ≤ x * ‖hankel1 j y (ℓ - 1) x‖ + ℓ * ‖hankel1 j y ℓ x‖ := htri
    _ ≤ x ^ 2 * E * D / x ^ (ℓ + 1) + ℓ * (E * D / x ^ (ℓ + 1)) := add_le_add h1 h2
    _ = (x ^ 2 + ℓ) * E * D / x ^ (ℓ + 1) := by ring

end Thesis
