# Known results for proofs 01–07 (far-field operator, multipoles, SVD, ellipsoid)

Thesis conventions (from `chapters/02_background.tex`), needed for every comparison below:
- time dependence exp(-iωt); outgoing = h_l^(1)
- far-field operator (FF J)(r̂) = c P_r̂ ∫_{B_a} J(r') e^{-ik r̂·r'} dV' with c = iωμ/(4π√Z) = ik√Z/(4π)
- normalized VSH Ψ_lm = ∇_Ω Y/√(l(l+1)) and Φ_lm = r̂×∇_Ω Y/√(l(l+1)); Y_l^m with Condon–Shortley phase
- M^s = ∇×(r ψ)/√(l(l+1)) and N^s = ∇×M^s / k
- currents in L²(B_a), far fields in L²_t(S²)

**Main finding.** The thesis' central result, the SVD in Thm. 06, has been published by Griesmaier & Sylvester (2018): same singular values, same singular vectors, same multipole norms over the ball. They work with k = 1 and without the constant c. Converting between the two normalizations is done below.

## Q1: Is the SVD of the EM radiation operator (currents in a ball to tangential far field) published, and with which singular values? (proofs 06, 07, 05-reg, 04-Cor.)

### Takeaway
Yes, this exact result is published, and it covers both TE and TM. Griesmaier & Sylvester, "Uncertainty principles for inverse source problems for electromagnetic and elastic waves", Inverse Problems 34 (2018) 065003, Sect. 4.1, Eqs. (21a)–(21e). Their operator is the thesis operator without the constant c and with k = 1. After rescaling by k and multiplying by |c| = k√Z/(4π), their singular values match the thesis exactly: (σ^TE)² = k²Z ∫₀^a j_l(kr)² r² dr and (σ^TM)² = Z ∫₀^a [(d/dr(r j_l(kr)))² + l(l+1) j_l(kr)²] dr. The scalar analogue is in Griesmaier & Sylvester, SIAM J. Appl. Math. (2017), Eq. (3.4).

### Cited Findings
- **Operator.** G&S 2018 define the electric far field as A(θ) = Π_{θ⊥} ∫ e^{-iθ·y} J(y) dy (Eq. (11)) and the operator F^(t)_{B_R(0)} f := Π_t(f̂|_{S²}) : L²(B_R(0),C³) → L²_t(S²,C³) (Eqs. (12), (17a)). They call it the "tangential projected restricted Fourier transform" and set k = 1 by rescaling lengths ("replacing all parameters with the same units as x by k times that quantity"). — [Griesmaier & Sylvester 2018, IOP, DOI 10.1088/1361-6420/aab45c](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **VSH (Eq. (19)).** U_n^m := Grad Y_n^m/√(n(n+1)) and V_n^m := −Curl Y_n^m/√(n(n+1)) = ν×U_n^m. They are orthonormal bases of the spheroidal and toroidal spaces, and {Y_n^m} can be any orthonormal basis of degree n. So U = thesis Ψ_lm and V = thesis Φ_lm. — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Wave functions.** M_n^m(x) := −√(n(n+1)) j_n(|x|) V_n^m(x̂), i.e. √(l(l+1)) × thesis M^reg (thesis M^reg = −j_l Φ). They also give curl M_n^m explicitly as a combination of j_n Y x̂ and (j_n + |x| j_n') U, citing Kirsch & Hettlich 2015, Thm. 2.43. — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Orthogonality relations in B_R(0), stated as "a short computation":**
  - ∫ M·M̄' = δ n(n+1) ∫₀^R j_n² r² dr
  - ∫ curl M·curl M̄' = δ n(n+1) ∫₀^R [n(n+1) j_n² + (j_n + r j_n')²] dr
  - ∫ M·curl M̄' = 0

  Up to the factor n(n+1) from their normalization, these are exactly thesis Lemma 05, Eqs. (norm_M_reg) and (norm_N_reg), plus the orthogonality claim for s = reg, at k = 1. Note j_n + r j_n' = d/dr(r j_n). — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Derivation route.** They do not use the adjoint. They expand curl_x curl_x(Φ(x−y)p) in N_n^m(x) M_n^m(y) and curl N curl M, citing Colton–Kress 3rd ed., p. 222. They use the far fields (N_n^m)^∞ = −(4π/i^{n+1}) √(n(n+1)) V_n^m and (curl N_n^m)^∞ = (4π/i^n) √(n(n+1)) U_n^m (Eq. (20), citing Colton–Kress 3rd ed., Thm. 6.28). This gives an explicit expansion of F^(t) f in U, V with coefficients ∫ M·f and ∫ curl M·f. That expansion is the analogue of thesis Thm. 07, Eq. (FarFieldRepresentation), and Cor. FFMultipoles. — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Singular system, Eq. (21).** For n ≥ 1 and |m| ≤ n:
  - (σ^(s))² = 4π r_n²(R) := (4π)² ∫₀^R [n(n+1) j_n² + (j_n + r j_n')²] dr (TM / spheroidal)
  - (σ^(t))² = 4π s_n²(R) := (4π)² ∫₀^R j_n² r² dr (TE / toroidal)
  - left singular vectors u^(s) = U_n^m and u^(t) = V_n^m
  - right singular vectors v^(s) = (4π/(n(n+1)))^{1/2} i^{n−1} curl M_n^m / r_n(R) and v^(t) = −(4π/(n(n+1)))^{1/2} i^n M_n^m / s_n(R)

  The multiplicity 2n+1 is implicit (σ is independent of m). — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Closed forms (Appendix A, Eq. (A.2)).** s_n²(R) = 2πR³ (j_n²(R) − j_{n−1}(R) j_{n+1}(R)), quoted from the 3D scalar paper via DLMF 10.22.5. Also t_n² = s_n² + 2πR² (j_n²)'(R) and r_n² = t_n² + 4πR j_n²(R), obtained "integrating by parts and using the spherical Bessel equation". Sum rules (Lemma A.1): Σ(2n+1) r_n² = (4π/3)R³ + 4πR and Σ(2n+1) s_n² = (4π/3)R³. They also prove decay bounds for n ≳ R. — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Minimal-power source (Sect. 4.4).** The minimum-L²-norm source radiating A has ‖f*_A‖² = (1/4π) Σ_n (‖A_n^(s)‖²/r_n² + ‖A_n^(t)‖²/s_n²). This is the Picard / pseudo-inverse form of the same SVD, and it is the basis of their "regularized Picard criterion". — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Scalar 3D analogue.** F_{B_R(0)} f := f̂|_{S²} on L²(B_R(0)) → L²(S²) has the singular system (σ_n^m)² = 4π s_n²(R) := 4π ∫_{B_R(0)} j_n²(|y|) dy, u = Y_n^m and v = √(4π) i^n j_n(|y|) Y_n^m(φ_y)/s_n(R) (preprint Eqs. (3.3)–(3.4); equation numbers in the published version may differ). They derive it from the Funk–Hecke formula (3.2), ∫_{S²} e^{±iθ·x} Y_n(θ) ds(θ) = 4π(±i)^n j_n(r) Y_n(x̂), citing Colton–Kress 2nd ed., p. 32. — [Griesmaier & Sylvester, "Uncertainty principles for three-dimensional inverse source problems", SIAM J. Appl. Math. 2017, DOI 10.1137/17M111287X](https://epubs.siam.org/doi/10.1137/17M111287X); [preprint PDF](https://sites.math.washington.edu/~sylvest/papers/uncertainty3D.pdf)
- **Earlier engineering-side minimum-energy work.** The minimum-L²-norm current for a prescribed field outside a spherical source volume was obtained through the multipole expansion and a linear operator formalism. The abstract is the only part verified; I did not see whether singular values are written out explicitly. — [Marengo & Devaney, IEEE TAP 47(2), 410–412, 1999](https://ieeexplore.ieee.org/document/761085/)
- **Scalar minimum-energy sources with a spherical example.** Marengo, Devaney & Ziolkowski, "Inverse source problem and minimum-energy sources", JOSA A 17(1), 34–45 (2000), DOI 10.1364/JOSAA.17.000034. — [Arizona experts page](https://experts.arizona.edu/en/publications/inverse-source-problem-and-minimum-energy-sources/)
- **Vector extension in inhomogeneous media.** Devaney, Marengo & Li, Part II (vector formulation), SIAM J. Appl. Math. (2008), DOI 10.1137/070689875. Not checked for a ball SVD. — [SIAM](https://epubs.siam.org/doi/10.1137/070689875)

### Inferences
These are my own computations from the cited formulas.

- **Singular values: equal to the thesis'.** Undo k = 1 with y → ky. The operator ∫_{B_a} e^{-ik θ·y} J dy then has σ_k = k^{-3/2} σ_1(ka). This gives:
  - TE: σ² = (4π)² ∫₀^a j_l(kr)² r² dr
  - TM: σ² = (4π)² k^{-2} ∫₀^a [(d/dr(r j_l(kr)))² + l(l+1) j_l(kr)²] dr

  Multiplying by |c|² = k²Z/(16π²) gives exactly thesis (σ^TE)² = k²Z‖M^reg‖² and (σ^TM)² = Z ∫₀^a[…]dr. Classification: **identical result, only the normalization of the operator differs** (constant c, k = 1).
- **Right singular vectors: same, with an extra phase.** Converted to thesis notation, G&S give v^(t) = −i^n M̂ = i^{n+2} M̂ and v^(s) = i^{n−1} N̂. The thesis has i^{l+1} M̂ and i^{l+2} N̂. The difference is a factor −i, which is exactly the phase of c = i|c|, so the two are consistent.
- **Left singular vectors: identical.** G&S U, V = thesis Ψ, Φ, including the sign convention (V = ν×U, thesis r̂×Ψ = Φ).
- **Proof 05, regular part: published.** ‖M^reg‖² and ‖N^reg‖² in L²(B_a) and their orthogonality are in G&S 2018 Sect. 4.1 at k = 1, unnormalized (factor n(n+1)). The closed forms of both integrals are in G&S 2018 App. A, Eq. (A.2), and in the 3D scalar paper App. A.
- **Cor. FFMultipoles (FF M^reg ∝ ‖M‖² Φ): implied.** It follows from G&S's explicit expansion of F^(t) f (coefficients ∫ M·f and ∫ curl M·f), up to normalization.
- **Thm. 07 (representation plus Bessel inequality): the generic SVD expansion.** G&S give the same expansion explicitly. The **ellipsoid statement, Cor. FarFieldEllipsoid,** is the general fact that a compact operator maps the unit ball onto {Σ x_n σ_n u_n : Σ|x_n|² ≤ 1}. G&S do not phrase it as an ellipsoid. Their Sect. 4.4, "far fields radiated by power-limited sources", describes the same set via ‖f*_A‖ ≤ √P. Classification: equivalent content, different formulation.

### Gaps
- I could not access the full text of Marengo–Devaney 1999 (IEEE TAP), Devaney's book (CUP 2012, Ch. 5 "The inverse source problem" and Ch. 11 on EM), Hansen 1988 or Kristensson 2016 to check for an explicit EM ball-SVD with singular values. G&S 2018 is the only primary source I verified that has the exact singular values.
- Possible earlier sources not checked: Bucci–Franceschetti / Bucci–Isernia (degrees of freedom, Radio Sci. 1997), Piestun & Miller (JOSA A 2000), Albanese & Monk (Inverse Problems 2006), Ammari–Bao–Fleming (2002).
- G&S do not cite an earlier source for their EM SVD. They present it as derived.

## Q2: Where are the adjoint far-field operator (proof 01) and the vector plane-wave expansion / FF* on VSH (proof 04) published?

### Takeaway
- **Proof 01.** The adjoint of FF is, up to the constant c̄, the electromagnetic Herglotz operator H g(x) = ∫ g(d) e^{ikx·d} ds(d). The pair H / H* (with H* f(d) = d×∫ f e^{-ikd·x} dx ×d, the thesis' P_r̂ ∫ … ) is standard in the factorization-method literature (Kirsch 2004; Kirsch–Grinberg 2008, Maxwell chapter), where it is stated as "well-known". So it is published in an identical form, up to the scalar c.
- **Proof 04.** FF* Φ = k√Z i^{l+1} M^reg and FF* Ψ = k√Z i^{l+2} N^reg are equivalent to the integral representation of regular spherical vector waves by plane waves: ∫ A_τlm(k̂) e^{ik k̂·r} dΩ = 4π i^{l+1−τ} v_τlm(kr). This is the vector plane-wave expansion in Kristensson's notes, Eqs. (2.22)–(2.23). It is also implicit in G&S 2018 via the far fields (20) of N and curl N together with the dyadic Green expansion.

### Cited Findings
- **Herglotz operator and its adjoint.** H₁ g(x) = ∫_{S²} g(d) e^{ikx·d} ds(d) maps L²_t(S²) → L²(Ω)³ and is described as "well-known" to be compact and injective. Its adjoint is (H₁* f)(d) = d × ∫_Ω f(x) e^{-ikd·x} dx × d. Thesis FF = c·H₁* (because d×(·)×d = (I − dd^T)), so FF* = c̄ H₁, i.e. thesis Eq. (AdjFFOp). — [Le & Nguyen, arXiv:2412.11825, Sect. 2/3](https://arxiv.org/pdf/2412.11825). They follow Kirsch's factorization method; the original setting is Kirsch, "The factorization method for Maxwell's equations", Inverse Problems 20 (2004) S117–S134 (cited as [13] in [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)), and Kirsch & Grinberg, *The Factorization Method for Inverse Problems* (OUP 2008), Maxwell chapter — [book TOC description](https://www.academia.edu/80676177/The_Factorization_Method_for_Inverse_Problems)
- **Kristensson's VSH and plane-wave expansion.** A_1lm = ∇×(r Y_lm)/√(l(l+1)) = ∇Y×r/√(l(l+1)) (i.e. A_1 = −thesis Φ), A_2lm = r∇Y/√(l(l+1)) (= thesis Ψ) and A_3 = r̂ Y. Plane-wave expansion: E_0 e^{ik k̂_i·r} = Σ a_τlm v_τlm(kr) with a_τlm = 4π i^{l+1−τ} A†_τlm(k̂_i)·E_0 (Eqs. (2.22)–(2.23); proof left as Problem 2.3). Here † means e^{imφ} → e^{−imφ}, i.e. complex conjugation of the angular part. — [Kristensson, *Spherical Vector Waves* (lecture notes, 2014; excerpt from *Scattering of Electromagnetic Waves by Obstacles*, SciTech 2016)](https://images.shoutwiki.com/engineeringsciencewiki/a/a1/SphericalVectorWavesKristensson.pdf)
- **Kristensson's far-field and Green expansions.** Far-field amplitude of outgoing expansions: F(r̂) = √(η₀η) Σ i^{−l−2+τ} f_n A_n(r̂) (Eq. (2.27)). Green dyadic expansion: G_e·a = ik Σ u_n(kr) v†_n(kr')·a for r > r' (Eq. (2.31)). Together these give the forward map J → far field in VSH coefficients. — [Kristensson notes](https://images.shoutwiki.com/engineeringsciencewiki/a/a1/SphericalVectorWavesKristensson.pdf)
- **G&S 2018 route.** Far fields (N_n^m)^∞ = −4π i^{−(n+1)} √(n(n+1)) V_n^m and (curl N_n^m)^∞ = 4π i^{−n} √(n(n+1)) U_n^m (Eq. (20); citing Colton–Kress 3rd ed., Thm. 6.28). Expansion of curl curl(Φ(x−y)p) in radiating × regular vector wave functions: Colton–Kress 3rd ed., p. 222. — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Scalar Funk–Hecke formula,** used for the scalar analogue of Lemma 04: ∫_{S²} e^{±iθ·x} Y_n(θ) ds(θ) = 4π(±i)^n j_n(|x|) Y_n(x̂), citing Colton–Kress 2nd ed. (1998), p. 32. — [G&S 3D preprint, Eq. (3.2)](https://sites.math.washington.edu/~sylvest/papers/uncertainty3D.pdf)

### Inferences
- **Kristensson's expansion implies thesis Lemma 04.** Integrating Kristensson's dyadic plane-wave expansion against A_n'(k̂) over S² and using VSH orthonormality gives ∫ A_τlm(k̂) e^{ik k̂·r} dΩ = 4π i^{l+1−τ} v_τlm(kr). With Φ = −A_1, v_1 = M^reg, Ψ = A_2, v_2 = N^reg and FF* = −(ik√Z/4π) ∫(·) e^{ik r̂'·r} dΩ':
  - FF* Φ = −(ik√Z/4π)(−4π i^l M) = k√Z i^{l+1} M
  - FF* Ψ = −(ik√Z/4π)(4π i^{l−1} N) = k√Z i^{l+2} N

  These are exactly thesis Eq. (FFAdjVSH). Classification: **identical content.** It is the "integral (plane-wave) representation of regular spherical vector waves", in a different notation and with the adjoint-operator constant c̄.
- **Sign and phase checks.** Kristensson uses exp(−iωt) and h^(1) outgoing, like the thesis. His A_1 has the opposite sign of the thesis Φ, which is compensated by his v_1 = j_l A_1 versus thesis M = −j_l Φ. So v_1 = M^reg identically.
- **Lemma PhiDegree (components of Φ_lm lie in span{Y_l^{m−1}, Y_l^m, Y_l^{m+1}}).** This is the standard action of L_± and L_z on Y_l^m. Together with the scalar Funk–Hecke formula it gives the "vector Funk–Hecke" identity ∫ e^{ikθ·x} Φ_lm(θ) dΩ = 4π i^l j_l(kr) Φ_lm(x̂). I did not find a source that states it in exactly that form; see Gaps.

### Gaps
- I could not verify the exact Colton & Kress theorem and equation numbers in the 4th ed. (2019), e.g. for the Funk–Hecke formula, the vector wave functions M_n^m = curl{x u_n^m} (Sect. 6.5/6.6) and the electric Herglotz wave function. The numbers above (3rd ed. Thm. 6.28 and p. 222; 2nd ed. p. 32) are as cited by G&S, so they are secondary.
- Not checked: Jackson (3rd ed., Sect. 9.7/10.4, plane-wave multipole expansion), Stratton (1941, Sect. 7.11?), Tsang–Kong–Ding, Nédélec (2001), Mishchenko–Travis–Lacis (2002, App. C), and Boström–Kristensson–Ström (1991), which is commonly cited for the integral representations of spherical vector waves.

## Q3: Are the multipole forms (proofs 02, 03) and the multipole norms (proof 05) published, including closed forms?

### Takeaway
- **Proofs 02 and 03: identical, standard textbook formulas.** Kristensson's regular, outgoing and incoming spherical vector waves are exactly M^s = −z_l Φ (02) and N^s = (1/(kr))(d/dr)[r z_l] Ψ + √(l(l+1)) z_l/(kr) Y r̂ (03). Kirsch & Hettlich 2015, Thm. 2.43, is cited by G&S for curl M.
- **Proof 05.** The ball norms and orthogonality are in G&S 2018 (k = 1, unnormalized), and closed forms are in G&S App. A and DLMF 10.22.5. The sphere norms ‖M^out‖² = R²|h_l^(1)(kR)|² and ‖N^out‖² follow directly from VSH orthonormality. I found no source that states them as a lemma.

### Cited Findings
- **Kristensson (2.4)–(2.6).** u_1lm = h_l^(1)(kr) A_1lm and u_2lm = ((kr h_l^(1)(kr))'/(kr)) A_2lm + √(l(l+1)) (h_l^(1)(kr)/(kr)) A_3lm. The same holds for the incoming waves w (h^(2)) and the regular waves v (j_l), with v_2 = (1/k) ∇×v_1 (Eqs. (2.8)–(2.11)). Here ' = d/d(kr), so (kr z)'/(kr) = (1/(kr)) d/dr[r z(kr)]. — [Kristensson notes, Sect. 2.2](https://images.shoutwiki.com/engineeringsciencewiki/a/a1/SphericalVectorWavesKristensson.pdf)
- **G&S 2018 curl formula.** curl M_n^m = (n(n+1)/|x|) j_n Y_n^m x̂ + (√(n(n+1))/|x|)(j_n + |x| j_n') U_n^m, citing Kirsch & Hettlich, *The Mathematical Theory of Time-Harmonic Maxwell's Equations* (Springer 2015), Thm. 2.43. — [G&S 2018](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c)
- **Ball norms.** Ball norms and orthogonality of M and curl M (see Q1), plus closed forms:
  - ∫₀^R j_n² r² dr = (R³/2)(j_n²(R) − j_{n−1}(R) j_{n+1}(R)) (DLMF 10.22.5)
  - 4π ∫₀^R[n(n+1) j_n² + (j_n + r j_n')²] dr = s_n² + 2πR²(j_n²)'(R) + 4πR j_n²(R)

  — [G&S 2018, App. A (A.1)–(A.2)](https://iopscience.iop.org/article/10.1088/1361-6420/aab45c); [G&S 3D preprint, App. A](https://sites.math.washington.edu/~sylvest/papers/uncertainty3D.pdf)
- **Kristensson's orthogonality relations,** Eqs. (2.15)–(2.21), are surface cross-product (reciprocity) relations, e.g. ∮(v_n × ∇×u†_n' − u†_n' × ∇×v_n)·ν dS = (i/k) δ. They are not L²-norm identities. — [Kristensson notes, Sect. 2.3](https://images.shoutwiki.com/engineeringsciencewiki/a/a1/SphericalVectorWavesKristensson.pdf)

### Inferences
- **Proof 02: identical.** Kristensson's v_1 = j_l A_1 with A_1 = −Φ is the thesis Lemma 02 statement M = −z_l Φ, normalization and sign included.
- **Proof 03: identical.** Kristensson's (2.4)–(2.6) with A_2 = Ψ and A_3 = r̂Y is identical to thesis Eq. (ElectricMultipoles).
- **Proof 05, regular part: published.** It is in G&S 2018 up to normalization (factor n(n+1)) and k-scaling.
- **Proof 05, outgoing/incoming part on S_R: no lemma found.** The result is immediate. The equality of in and out norms comes from h^(2) = conj(h^(1)) for real arguments, which is standard (DLMF 10.47).

### Gaps
- I did not find a source that states ‖M^out_lm‖²_{L²(S_R)} and ‖N^out_lm‖²_{L²(S_R)} (with the full field including the radial component) as a lemma. Hansen's *Spherical Near-Field Antenna Measurements* (1988) and Kristensson's 2016 book were not accessible to check; they may contain them in a different normalization.
