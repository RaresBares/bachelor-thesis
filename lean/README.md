# Lean Proofs of the Thesis

Lean 4 + Mathlib formalizations of selected lemmas of the thesis.
In the thesis, these results are marked as Lemma^(L∃∀N), Proposition^(L∃∀N), Corollary^(L∃∀N) or Theorem^(L∃∀N) (environments `leanlemma`, `leanproposition`, `leancorrolary`, `leantheorem`, see `macros.tex`).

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
| Upper Bound on the Code Length (`lem:CodeLengthUpper`) | `ThesisLean/CodeLengthCovering.lean` |
| Lower Bound on the Code Length (`lem:CodeLengthLower`) | `ThesisLean/CodeLengthCovering.lean` |
| Number of Semi Axes of Bounded Degree (`lem:NFClassDegreeSum`) | `ThesisLean/DegreeSum.lean` |
| Growth of the Spherical Hankel Functions in the Degree (`lem:HankelGrowth`) | `ThesisLean/HankelGrowth.lean` |
| Recurrence Relation for the Derivatives (`lem:BesselRecurrence`) | `ThesisLean/BesselRecurrence.lean` |
| Upper Bound for the TE Singular Values (`prop:NFSVBoundTE`) | `ThesisLean/NFSingularValueBoundsTE.lean` |
| Lower Bound for the TE Singular Values (`prop:NFSVLowerTE`) | `ThesisLean/NFSingularValueBoundsTE.lean` |
| Upper Bound for the TM Singular Values (`prop:NFSVBoundTM`) | `ThesisLean/NFSingularValuesTM.lean` |
| Positivity of the Singular Values (`lem:NFSingularValuesPositive`) | `ThesisLean/NFSingularValuesTM.lean` |
| Bounds for the Far-Field Singular Values (`prop:FFSingularValueBounds`) | `ThesisLean/FFSingularValueBounds.lean` |
| Geometric Decay of the Far-Field Singular Values (`cor:FFSingularValuesGeometric`) | `ThesisLean/FFSingularValueBounds.lean` |
| Properties of the Sampling Points and Weights (`lem:SpherePointsProperties`) | `ThesisLean/SphereSampling.lean` |
| Trace of the Vector Sinc Kernel on the Diagonal (`cor:SincKernelTrace`) | `ThesisLean/SphereSampling.lean` |
| Code Length and Metric Entropy (`cor:CodeLengthCovering`) | `ThesisLean/CodeLengthTail.lean` |
| Finiteness of the Tail Sums (`lem:TailSumFinite`) | `ThesisLean/CodeLengthTail.lean` |
| Exponential Decay Beats Powers (`lem:ExpBeatsPower`, appendix) | `ThesisLean/ExpBeatsPower.lean` |
| Error of the Linear Truncation (`lem:NFTruncationError`) | `ThesisLean/NFTruncationBoundary.lean` |
| Optimality of the Multipoles on the Source Boundary (`cor:EffectiveExponentNFBoundary`) | `ThesisLean/NFTruncationBoundary.lean` |
| Aliasing Bound (`lem:AliasingBound`) | `ThesisLean/InterpolationBounds.lean` |
| Pointwise Bound on the Tail (`lem:TailPointwise`) | `ThesisLean/InterpolationBounds.lean` |
| Decay of the Singular Values (`cor:NFSingularValuesAsymptotic`) | `ThesisLean/DecayAndFFExponent.lean` |
| Optimal Exponent of the Far Fields (`thm:OptimalExponentFF`) | `ThesisLean/DecayAndFFExponent.lean` |
| Singular Value Decomposition with a Single Index (`lem:FarFieldSingleIndex`) | `ThesisLean/SingleIndexInterpError.lean` |
| Interpolation Error (`thm:InterpolationError`) | `ThesisLean/SingleIndexInterpError.lean` |
| Exact Quadrature (`lem:SphereQuadrature`) | `ThesisLean/QuadratureInnerProduct.lean` |
| Discrete Inner Product (`cor:DiscreteInnerProduct`) | `ThesisLean/QuadratureInnerProduct.lean` |
| Vector Spherical Harmonics on the Diagonal (`cor:SincKernelDiagonal`) | `ThesisLean/VSHDiagonal.lean` |
| Lower Bound on the Covering Number of an Ellipsoid (`lem:EllipsoidLower`) | `ThesisLean/EllipsoidCovering.lean` |
| Upper Bound on the Covering Number of an Ellipsoid (`lem:EllipsoidUpper`) | `ThesisLean/EllipsoidCovering.lean` |
| Metric Entropy of an Ellipsoid (`cor:EllipsoidEntropy`) | `ThesisLean/EllipsoidCovering.lean` |
| Real Far-Field Space as a Hilbert Space (`lem:RealFarFieldSpace`) | `ThesisLean/RealFarFieldSpace.lean` |
| Far Fields as an Ellipsoid with Real Coefficients (`lem:FarFieldRealEllipsoid`) | `ThesisLean/RealFarFieldSpace.lean` |
| Effective Rate and Optimal Exponent (`thm:effexp_le_optexp`) | `ThesisLean/EffectiveExponentFF.lean` |
| Effective Rate of the Far Fields and Optimality of the VSH (`thm:EffectiveExponentFF`) | `ThesisLean/EffectiveExponentFF.lean` |
| Degree of the Components of Φ_lm (`lem:PhiDegree`) | `ThesisLean/LegendreDegrees.lean` |
| Degrees of the θ-Factors (`lem:ThetaDegrees`) | `ThesisLean/LegendreDegrees.lean` |
| Covering Number of the TE Near Fields (`prop:CoveringNumber`) | `ThesisLean/CoveringNumberNF.lean` |
| Covering Number of the TM Near Fields (`prop:CoveringNumberTM`) | `ThesisLean/CoveringNumberNF.lean` |
| Effective Best M-Term Approximation Rate of the Near Fields (`thm:EffectiveExponentNF`) | `ThesisLean/EffectiveExponentNF.lean` |
| Effective Best M-Term Approximation Rate of the TE Near Fields on the Boundary (`thm:EffectiveExponentNFBoundary`) | `ThesisLean/EffectiveExponentNF.lean` |
| Basis and Expansion of the Band-Limited Far Fields (`lem:BandLimitedBasis`) | `ThesisLean/SincKernel.lean` |
| Properties of the Vector Sinc Kernel (`lem:SincKernelProperties`) | `ThesisLean/SincKernel.lean` |
| Reproducing Property (`lem:SincKernelReproducing`) | `ThesisLean/SincKernel.lean` |
| Interpolation Formula (`thm:SphereInterpolation`) | `ThesisLean/SphereInterpolation.lean` |
| Range of the Interpolation Operator (`lem:InterpolationProjection`) | `ThesisLean/SphereInterpolation.lean` |
| Interpolation Formula in the Sampling Dictionary (`lem:InterpolationDictionary`) | `ThesisLean/SamplingDictionary.lean` |
| Optimality of the Sampling Dictionary (`thm:SamplingDictionary`) | `ThesisLean/SamplingDictionary.lean` |
| Optimal Exponent of the TE Near Fields (`thm:OptimalExponentNF`) | `ThesisLean/OptimalExponentNF.lean` |
| Optimal Exponent of the TM Near Fields (`thm:OptimalExponentNFTM`) | `ThesisLean/OptimalExponentNF.lean` |

The spherical Bessel and Hankel functions are not part of Mathlib.
The corresponding Lean files treat them as arbitrary functions and assume exactly the formulas of Olver et al. (DLMF) that the thesis cites in these proofs.
Where a proof cites another result of the thesis that is not formalized (for example the norm formulas of the multipoles, `lem:MultipoleNorms`), its statement is an explicit hypothesis of the Lean theorem; each file lists these hypotheses with their labels in its header.
All other steps are verified.

## Build

```sh
cd lean
lake exe cache get   # download the precompiled Mathlib (first time only)
lake build
```
