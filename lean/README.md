# Lean Proofs of the Thesis

Lean 4 + Mathlib formalizations of selected lemmas of the thesis.
In the thesis, these lemmas are marked as Lemma^(L∃∀N) (environment `leanlemma`, see `macros.tex`).

| Lemma (label) | File |
|---|---|
| Bounds for Spherical Bessel Functions (`lem:BesselBounds`) | `ThesisLean/BesselBounds.lean` |
| Bounds for Spherical Hankel Functions (`lem:HankelBounds`) | `ThesisLean/HankelBounds.lean` |
| Spherical Bessel and Hankel Functions of Large Order (`lem:LargeOrder`) | `ThesisLean/LargeOrder.lean` |
| Largest Admitted Degree (`lem:NFLargestDegree`) | `ThesisLean/LargestAdmittedDegree.lean` |
| Discrete Orthogonality (`lem:DiscreteOrthogonality`) | `ThesisLean/DiscreteOrthogonality.lean` |
| Exactness in the Azimuth (`lem:AzimuthExactness`) | `ThesisLean/AzimuthExactness.lean` |
| Monotonicity of the Code Length (`lem:CodeLengthMonotone`) | `ThesisLean/CodeLength.lean` |
| Code Length of a Union (`lem:CodeLengthUnion`) | `ThesisLean/CodeLength.lean` |
| Code Length of a Sum (`lem:CodeLengthSum`) | `ThesisLean/CodeLength.lean` |
| Optimal Exponent of Combined Classes (`lem:ExponentCombinedClasses`) | `ThesisLean/CodeLength.lean` |

The spherical Bessel and Hankel functions are not part of Mathlib.
The corresponding Lean files treat them as arbitrary functions and assume exactly the formulas of Olver et al. (DLMF) that the thesis cites in these proofs; all other steps are verified.

## Build

```sh
cd lean
lake exe cache get   # download the precompiled Mathlib (first time only)
lake build
```
