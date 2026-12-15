/-
Lemma (Largest Admitted Degree), proofs/18_EffectiveExponentNF.tex,
label `lem:NFLargestDegree`.

Let `M ∈ ℕ` with `M ≥ 3`.  Then the largest degree
  `L_M = max {L ∈ ℕ : L (L + 2) ≤ M}`
exists and satisfies `M < (L_M + 1)(L_M + 3) ≤ (L_M + 2)^2`.
If, in addition, `M ≥ 4`, then `L_M + 1 > √M - 1 ≥ √M / 2`.
-/
import ThesisLean.Common

namespace Thesis

/-- The set `{L ∈ ℕ : L (L + 2) ≤ M}` of admitted degrees (`ℕ` starts at `1` in the thesis). -/
def admittedDegrees (M : ℕ) : Set ℕ := {L | 1 ≤ L ∧ L * (L + 2) ≤ M}

/-- The largest admitted degree `L_M`. -/
def largestDegree (M : ℕ) : ℕ := Nat.findGreatest (fun L => L * (L + 2) ≤ M) M

theorem largestAdmittedDegree (M : ℕ) (hM : 3 ≤ M) :
    IsGreatest (admittedDegrees M) (largestDegree M) ∧
    M < (largestDegree M + 1) * (largestDegree M + 3) ∧
    (largestDegree M + 1) * (largestDegree M + 3) ≤ (largestDegree M + 2) ^ 2 ∧
    (4 ≤ M → Real.sqrt M - 1 < (largestDegree M : ℝ) + 1 ∧
      Real.sqrt M / 2 ≤ Real.sqrt M - 1) := by
  set L := largestDegree M with hL
  -- Every admitted degree is at most `M`, so the maximum over `{0, …, M}` is the maximum.
  have hle : ∀ L', L' * (L' + 2) ≤ M → L' ≤ M := fun L' h => by nlinarith
  -- The degree `1` is admitted, because `M ≥ 3`.
  have h1 : 1 ≤ L := Nat.le_findGreatest (P := fun L => L * (L + 2) ≤ M) (by omega) (by omega)
  have hspec : L * (L + 2) ≤ M := Nat.findGreatest_spec (P := fun L => L * (L + 2) ≤ M)
    (m := 1) (by omega) (by omega)
  -- Maximality: `L + 1` is not admitted.
  have hmax : M < (L + 1) * (L + 3) := by
    by_contra h
    have h' : (L + 1) * (L + 1 + 2) ≤ M := by rw [not_lt] at h; simpa using h
    have : L + 1 ≤ L := Nat.le_findGreatest (P := fun L => L * (L + 2) ≤ M) (hle _ h') h'
    omega
  refine ⟨⟨⟨h1, hspec⟩, fun L' hL' =>
    Nat.le_findGreatest (P := fun L => L * (L + 2) ≤ M) (hle _ hL'.2) hL'.2⟩, hmax,
    by nlinarith, fun h4 => ⟨?_, ?_⟩⟩
  · -- `√M < L + 2`, because `M < (L + 2)^2`.
    have hM' : (M : ℝ) < ((L : ℝ) + 2) ^ 2 := by
      have : M < (L + 2) ^ 2 := by nlinarith
      exact_mod_cast this
    have := (Real.sqrt_lt' (by positivity)).mpr hM'
    linarith
  · -- `√M ≥ 2`, because `M ≥ 4`.
    have : (2 : ℝ) ≤ Real.sqrt M :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 2 ^ 2 ≤ M by omega))
    linarith

end Thesis
