# Known results in proof files 19–24 (sampling, kernel, quadrature, hyperinterpolation of band-limited far fields)

Scope: for each claim in `proofs/19_DiscreteOrthogonality.tex` … `proofs/24_SamplingDictionary.tex`, is this exact statement already published, and where?
Notation in the thesis: V_L = span{Φ̂_lm, Ψ̂_lm : 1 ≤ l ≤ L}, Ψ̂ = ∇_Ω Y / sqrt(l(l+1)), Φ̂ = r̂ × Ψ̂, K_L = Σ Φ̂Φ̂^H + Ψ̂Ψ̂^H, grid = (L+1) Gauss–Legendre nodes in cos θ × (2L+1) equispaced φ, R_L G = Σ_q w_q K_L(·,p_q) G(p_q).

Overall verdict in brief (details below):
- 19, 20 (all parts), 21, 22 are published, either in exactly this form or as the scalar case plus the obvious vector transfer. The closest vector sources are Ganesh–Le Gia–Sloan 2011 (Math. Comp.), Pieper 2009 (J. Approx. Theory, "Vector hyperinterpolation on the sphere"), Plattner–Simons 2014 (ACHA) and Freeden–Schreiner 2009.
- Important terminology point: the thesis's "interpolation operator" R_L is **vector hyperinterpolation** in Sloan's sense (Sloan 1995). It reproduces V_L but does **not** interpolate the samples, because 2(L+1)(2L+1) sample values exceed dim V_L = 2((L+1)^2 − 1). Sloan 1995 shows that hyperinterpolation interpolates iff the quadrature is minimal.
- 23: the aliasing lemma is the vector form of the first inequality in Sloan 1995, Theorem 1. The *error theorem with the singular-value tail S_L^2* was not found in this form. The published analogue is Sloan's ||L f − f||_2 ≤ 2 V^{1/2} E_L(f).
- 24 (sampling dictionary, effective rate ∞): not found.

## Q1: File 19 – Discrete orthogonality of exponentials and exactness of the trapezoidal rule

### Takeaway
Lemma 19 is classical textbook material (discrete orthogonality of the DFT basis, and the N-point trapezoidal rule is exact for trigonometric polynomials of degree ≤ N−1). It is identical to the published statements. No online source was fetched to give a theorem number.

### Cited Findings
- Ganesh–Le Gia–Sloan use the same azimuthal rule (φ_q = 2qπ/M) inside a "Gauss-rectangle" rule. They state that the product rule is exact for spherical polynomials of degree M−1, which relies on exactly this trapezoidal exactness. See eq. (3.6) of M. Ganesh, Q. T. Le Gia, I. H. Sloan, "A pseudospectral quadrature method for Navier–Stokes equations on rotating spheres", Math. Comp. 80 (2011) 1397–1430 — [ar5iv 1009.3308](https://ar5iv.labs.arxiv.org/html/1009.3308), [AMS](https://www.ams.org/mcom/2011-80-275/S0025-5718-2010-02440-8/)

### Inferences
- Status: identical, standard. Cite any numerical-analysis text instead of proving it, or keep the five-line proof.

### Gaps
- Candidate references with exact numbers, from prior knowledge and not verified in this session: L. N. Trefethen & J. A. C. Weideman, "The exponentially convergent trapezoidal rule", SIAM Review 56(3) (2014) 385–458, Sec. 2/3 (trapezoidal rule exact for trig. polynomials of degree < N); R. Kress, *Numerical Analysis*, Springer 1998 (chapter on trigonometric interpolation); W. L. Briggs & V. E. Henson, *The DFT: An Owner's Manual*, SIAM 1995 (discrete orthogonality). Check the theorem numbers before citing.

## Q2: File 20 – Band-limited space V_L, vector sinc (reproducing) kernel, reproducing property, diagonal identity Σ_m|Ψ̂_lm|^2 = Σ_m|Φ̂_lm|^2 = (2l+1)/4π

### Takeaway
- The **diagonal lemma (cor:SincKernelDiagonal) is published verbatim**, up to the choice of real versus complex basis. It is the "vector spherical-harmonic addition theorem" in Plattner & Simons 2014, eqs. (24)–(25), which attribute it to Freeden & Schreiner 2009.
- The definition of V_L and the projection Π_N appear, for the divergence-free (Φ-type) half, in Ganesh–Le Gia–Sloan 2011, eqs. (3.2)–(3.3).
- The matrix-valued reproducing kernel itself is standard in the Freeden–Schreiner vector Legendre kernel framework (§5.15 "Vector Legendre kernels"). Its exact formula and equation number could not be verified online.

### Cited Findings
- Plattner & Simons define B_lm = ∇_1 Y_lm / sqrt(l(l+1)) and C_lm = −r̂ × ∇_1 Y_lm / sqrt(l(l+1)) (their eqs. (19)–(20)), with real orthonormal Y_lm. These are the thesis's Ψ̂ and −Φ̂. They are orthonormal (eqs. (22)–(23)). Quote: "The vector spherical-harmonic addition theorem [57] comprises the identities Σ_{m=−l}^{l} P_lm(r̂)·P_lm(r̂) = Σ_m B_lm(r̂)·B_lm(r̂) = Σ_m C_lm(r̂)·C_lm(r̂) = (2l+1)/(4π)" (eqs. (24)–(25), Sec. 2.2), where [57] = W. Freeden & M. Schreiner, *Spherical Functions of Mathematical Geosciences: A Scalar, Vectorial, and Tensorial Setup*, Springer 2009. The same paper gives dim S_L = 3(L+1)^2 − 2 for the space including the radial P-family, so the tangential part has dimension 2((L+1)^2 − 1), matching the thesis's dim V_L. — A. Plattner, F. J. Simons, "Spatiospectral concentration of vector fields on a sphere", Appl. Comput. Harmon. Anal. 36 (2014) 1–22, [arXiv:1306.3201](https://arxiv.org/abs/1306.3201)
- Plattner & Simons use the addition theorems (24)–(25) to compute the vector Shannon number (their eqs. (69)–(71)). This is the same use the thesis makes of the diagonal (a trace of the kernel / pointwise bound). — [arXiv:1306.3201](https://arxiv.org/abs/1306.3201)
- Freeden–Schreiner's book is built "based on variants of the addition theorem, Funk–Hecke formulas, and Helmholtz as well as Hardy–Hodge decompositions" (2nd ed. Birkhäuser 2022, enlarged from the 2009 Springer edition). A table of contents seen via search lists "Vectorial Addition Theorem" (§5.9) and "Vector Legendre Kernels" (§5.15). — [Springer book page](https://www.springer.com/book/9783662656921); TOC seen only via an unofficial copy, so section numbers are unconfirmed
- Ganesh–Le Gia–Sloan define Z_{L,m} = λ_L^{-1/2} Curl Y_{L,m}, λ_L = L(L+1) (eq. (2.17)), V_N = span{Z_{L,m}: 1 ≤ L ≤ N, |m| ≤ L}, dim V_N = N^2 + 2N (eq. (3.2)), and the orthogonal projection Π_N v = Σ v̂_{L,m} Z_{L,m} (eq. (3.3)). This is the thesis's V_L and reproducing property restricted to the Φ̂ family (divergence-free fields). — [ar5iv 1009.3308](https://ar5iv.labs.arxiv.org/html/1009.3308)
- A search snippet of a plasmonics paper (arXiv:1810.07965) reports the matrix version Σ_{m,τ} A*A = (2l+1)/(4π) · identity for vector spherical harmonics. This is a stronger, direction-independent form of the diagonal identity. It was seen only as a snippet. — [arXiv:1810.07965](https://arxiv.org/pdf/1810.07965)

### Inferences
- cor:SincKernelDiagonal: **identical** to Plattner–Simons (2014) eqs. (24)–(25) / Freeden–Schreiner (2009), vectorial addition theorem. The complex versus real basis makes no difference, because Σ_m |·|^2 is invariant under a unitary change of basis within degree l. Cite it rather than claim it. The thesis's proof via Δ_Ω|Y|^2 (Unsöld + eigenvalue) is a standard derivation.
- lem:SincKernelReproducing: that the projection onto a finite-dimensional space with an orthonormal basis has the kernel Σ e_i e_i^H is generic Hilbert-space theory. The vector-spherical instance is in Freeden–Schreiner (vector Legendre kernels). Ganesh–Le Gia–Sloan give the coefficient form only. Status: known; the published versions differ only in notation (and GLS covers only the Φ half).
- def:BandLimited: identical to GLS V_N for the Φ half. Plattner–Simons include the radial family. The thesis's version is the tangential union of both.

### Gaps
- Exact equation number of the matrix-valued kernel Σ (B B^T + C C^T) in Freeden–Schreiner 2009 / Freeden–Gervens–Schreiner 1998 (*Constructive Approximation on the Sphere*, Oxford, ch. on vector spherical harmonics). The full text was not accessible.
- Other candidate sources for matrix-valued kernels, from prior knowledge and not verified: Narcowich–Ward–Wright / Fuselier–Narcowich–Ward–Wright, "Error and stability estimates for surface-divergence free RBF interpolants on the sphere", Math. Comp. 78 (2009); E. J. Fuselier, G. B. Wright, "Stability and error estimates for vector field interpolation and decomposition on the sphere with RBFs", SIAM J. Numer. Anal. 47 (2009). These use matrix kernels built from surface curl/gradient of zonal kernels. The band-limited VSH kernel is the special case with a polynomial zonal kernel.
- DOI of Plattner–Simons (likely 10.1016/j.acha.2012.12.001; not verified).
- Barrera et al. 1985 and Edmonds were not checked.

## Q3: File 21 – (L+1) Gauss–Legendre × (2L+1) equispaced quadrature exact for products of two band-limited tangential fields; lem:ThetaDegrees

### Takeaway
The scalar product-Gauss rule (Gauss–Legendre in cos θ × trapezoid in φ, exact up to a given degree) is classical. It is used for vector fields with a Gauss-rectangle rule of M/2 × M points by Ganesh–Le Gia–Sloan 2011, eq. (3.6). The specific vector claim that (L+1)(2L+1) points integrate F^H G exactly for F, G ∈ V_L (equivalently: Ψ·Ψ', Φ·Φ', Φ·Ψ' are scalar polynomials of degree ≤ l+l') was **not found as a stated lemma**, though it is implicit in vector hyperinterpolation papers. lem:ThetaDegrees (degree counting of the associated Legendre factors) was not found as such.

### Cited Findings
- GLS 2011 eq. (3.6): Q_M(ψ) = (2π/M) Σ_{q=1}^{M} Σ_{p=1}^{M/2} w_p ψ(θ_p, φ_q), with cos θ_p and w_p the Gauss–Legendre nodes and weights, φ_q = 2qπ/M, M even. "Exact when ψ is a polynomial of degree M−1 on S", with M^2/2 points. The discrete inner product (v_1, v_2)_M = Q_M(v_1 · v_2) is eq. (3.7). For the trilinear Navier–Stokes form, exactness on V_N "holds, for example, if M = 3N+2" (eq. (3.8)), which shows that degree counting of products of vector harmonics is used. — [ar5iv 1009.3308](https://ar5iv.labs.arxiv.org/html/1009.3308)
- Atkinson & Han, *Spherical Harmonics and Approximations on the Unit Sphere: An Introduction*, LNM 2044, Springer 2012, Ch. 5 "Numerical Quadrature" (pp. 165–210), §5.3 "Gauss-type methods" on the sphere. The search summary placed the named "product Gauss formula" in §5.6.1 (unit disk). The sphere version could not be confirmed from the TOC alone. — [Springer](https://link.springer.com/10.1007/978-3-642-25983-8)

### Inferences
- def:SpherePoints + lem:SphereQuadrature: **known in substance**. The thesis's rule is GLS's Gauss-rectangle rule with L+1 Gauss nodes and 2L+1 instead of 2L+2 azimuths. It is scalar-exact for degree 2L (θ exact up to 2L+1, φ exact for |p| ≤ 2L). The vector extension (exactness for F^H G, F, G ∈ V_L) follows because Ψ_lm · conj(Ψ_l'm') = ½[Δ(Y conj Y') + (λ+λ') Y conj Y'] and Φ·conj Ψ' (a Jacobian/Poisson bracket of Y, Y') are scalar spherical polynomials of degree ≤ l+l'. This reduction is not printed in the sources checked. The thesis's direct proof via associated Legendre degrees (lem:ThetaDegrees) appears to be its own route.
- Spin-weight viewpoint: tangential fields = spin ±1 functions, so spin sampling theorems (McEwen & Wiaux 2011, IEEE Trans. Signal Process. 59(12), "A novel sampling theorem on the sphere"; Huffenberger & Wandelt 2010) cover the same space with equiangular grids. Not verified this session.
- Open question in the file ("minimal number of points?"): the rule is not minimal. Hyperinterpolation interpolates only for minimal rules (Sloan 1995, per the survey below), and here 2Q > dim V_L.

### Gaps
- Not verified: Stroud, *Approximate Calculation of Multiple Integrals*, Prentice-Hall 1971 (product formulas U_n on S^2); K. Atkinson, "Numerical integration on the sphere", J. Austral. Math. Soc. B 23 (1982) 332–347 (product Gauss rule exact for degree 2m−1 with m Gauss nodes × 2m azimuths); Swarztrauber 1979/1981 (SIAM J. Numer. Anal. 16(6), 18(2):191–210, [DOI 10.1137/0718015](https://epubs.siam.org/doi/10.1137/0718015)), which treat discrete vector harmonic analysis on Gaussian grids (abstract only seen).
- No source found that states lem:ThetaDegrees (degree bounds ℓ+ℓ', ℓ+ℓ'−2, ℓ+ℓ'−1 for the three θ-factors).

## Q4: File 22 – Reconstruction formula F = Σ w_q K_L(·,p_q) F(p_q) on V_L, operator R_L, discrete inner product

### Takeaway
This is (vector) hyperinterpolation. Scalar: Sloan 1995. Vector: Pieper 2009 (J. Approx. Theory, "Vector hyperinterpolation on the sphere") and GLS 2011 eqs. (3.9)–(3.10). The reproduction property L f = f on the polynomial space and the exact discrete inner product are **published (identical up to vector/scalar and kernel-vs-coefficient form)**.

### Cited Findings
- Sloan 1995 (I. H. Sloan, "Polynomial interpolation and hyperinterpolation over general regions", J. Approx. Theory 83 (1995) 238–254, DOI 10.1006/jath.1995.1119), as restated by An–Ran–Sommariva:
  - With a positive quadrature of exactness 2L, ⟨p,q⟩_N = ⟨p,q⟩ for p, q ∈ P_L (their (2.8)). This is the scalar form of cor:DiscreteInnerProduct.
  - L_L f := Σ ⟨f,Φ_ℓ⟩_N Φ_ℓ (their (2.9)).
  - "Lemma 2.1 (Lemma 5 in [30])": L_L f is the unique weighted discrete least-squares solution.
  - Source: [An, Ran, Sommariva, "Hybrid hyperinterpolation over general regions", arXiv:2305.05863](https://arxiv.org/abs/2305.05863)
- Survey: "Sloan showed that the L_n is a projection operator in the sense of L_n f = f ∀ f ∈ P_n". Sloan also showed that the interpolation condition holds iff the quadrature is minimal. — ["The path of hyperinterpolation: A survey", arXiv:2510.04904](https://arxiv.org/html/2510.04904v1)
- Vector version (divergence-free half): GLS 2011 eq. (3.9) L_N(v) = Σ (v, Z_{L,m})_M Z_{L,m}, "discrete orthogonal projection", and eq. (3.10) L_N(v) = Π_N(v) = v for v ∈ V_N. — [ar5iv 1009.3308](https://ar5iv.labs.arxiv.org/html/1009.3308)
- M. Pieper, "Vector hyperinterpolation on the sphere", J. Approx. Theory (published 30 March 2009), DOI 10.1016/j.jat.2008.05.002, zbMATH 1173.41002. Keywords: hyperinterpolation, vector spherical harmonics. The search summary says the "hyperinterpolation operator is obtained by discretizing the inner product in the orthogonal projection with respect to the spherical vector harmonics", and the paper studies the Lebesgue constant / uniform norm. — [MaRDI record](https://portal.mardi4nfdi.de/wiki/Item:Q1008716); [Bohrium abstract page](https://www.bohrium.com/paper-details/vector-hyperinterpolation-on-the-sphere/811893821599121409-965)

### Inferences
- thm:SphereInterpolation = reproduction property of vector hyperinterpolation with the Gauss-product rule, written in kernel form Σ w_q K_L(r,p_q)F(p_q). The kernel form is the same as the coefficient form (insert the coefficients). Status: known (GLS 2011 for Φ-half; Pieper 2009 likely for full tangential VSH, to be confirmed in the full text).
- def:InterpolationOperator = vector hyperinterpolation operator. Recommend renaming it, or adding a remark that it is "hyperinterpolation (Sloan 1995)": R_L G need not equal G at the nodes.
- cor:DiscreteInnerProduct: identical to the vector version of Sloan's exactness of the discrete inner product (GLS (3.7) + exactness).
- EM side: the sampling/interpolation of radiated fields from samples on spheres is the subject of Bucci–Gennarelli–Savarese, "Representation of electromagnetic fields over arbitrary surfaces by a finite and nonredundant number of samples", IEEE TAP 46(3) 1998 ([record](https://data.zhenzhi.com/details/1/912475107)), and of Hansen (ed.), *Spherical Near-Field Antenna Measurements*, Peregrinus 1988. These use Dirichlet-type kernels on equiangular grids and optimal-sampling interpolation (OSI), not Gauss–Legendre hyperinterpolation with a VSH kernel.

### Gaps
- Pieper 2009 full text (volume/pages, whether both Φ and Ψ families and which cubature exactness are assumed) was not accessible (the Elsevier redirect failed).
- Bucci–Gennarelli 2012 review (Int. J. Antennas Propag., DOI 10.1155/2012/319856) returned HTTP 403, so the interpolation formulas/error bounds there were not checked.

## Q5: File 23 – Aliasing lemma ||R_L G||^2 ≤ Σ w_q|G(p_q)|^2 and error theorem ||F − R_L F||^2 = ||F_>L||^2 + ||R_L F_>L||^2 ≤ max σ^2 + S_L^2 ≤ 2 S_L^2

### Takeaway
- lem:AliasingBound is the (vector) form of the stability step in Sloan 1995, Theorem 1 (||L f||_2 ≤ V^{1/2}||f||_∞, which comes from ||L f||_2^2 ≤ ⟨f,f⟩_N). The vector analogue ||L_N v|| ≤ C||v||_∞ is GLS 2011 eq. (3.11).
- The error theorem is a variant of Sloan's ||L f − f||_2 ≤ 2V^{1/2}E_L(f). The thesis uses the orthogonal projection and Pythagoras instead of the best uniform approximation, and bounds the result by the **far-field singular-value tail** S_L^2 = Σ_{ℓ>L}(2ℓ+1)(σ_TE^2+σ_TM^2). That specific statement was **not found**.

### Cited Findings
- "Lemma 4.1 (Theorem 1 in [30])": ||L_L f||_2 ≤ V^{1/2}||f||_∞ (4.1) and ||L_L f − f||_2 ≤ 2V^{1/2}E_L(f) (4.2), where V = measure of the domain (4π on S^2) and E_L(f) = best uniform approximation error from P_L. — [An–Ran–Sommariva, arXiv:2305.05863](https://arxiv.org/abs/2305.05863); same bounds as (1.7)–(1.8) in [survey arXiv:2510.04904](https://arxiv.org/html/2510.04904v1)
- GLS 2011 eq. (3.11): ||L_N(v)|| ≤ C||v||_∞ for continuous tangential v, and ||w − L_N(w)|| ≤ C N^{−k}||w||_{C^k}. They state these follow from "simple arguments used in Theorem 13 and Lemma 14 of [24]" (Sloan-type arguments). Their error analysis is otherwise based on Gevrey regularity. — [ar5iv 1009.3308](https://ar5iv.labs.arxiv.org/html/1009.3308)
- The pointwise bound |F_>L(r)|^2 ≤ S_L^2/(4π) uses the vector addition theorem (Plattner–Simons eqs. (24)–(25)), see Q2. — [arXiv:1306.3201](https://arxiv.org/abs/1306.3201)

### Inferences
- lem:AliasingBound: **known** (vector analogue of the inequality inside Sloan 1995 Thm 1; GLS 2011 (3.11) and Pieper 2009 for vector fields). The thesis's version, with Σ w_q|G(p_q)|^2 on the right instead of V||G||_∞^2, is the intermediate (sharper) step. That this intermediate step appears explicitly in Sloan's proof is from prior knowledge and was not verified in the full text.
- thm:InterpolationError: the decomposition "cut-off + aliasing" is a Pythagoras version of the standard hyperinterpolation error argument (Sloan uses L f − f = L(f−p) − (f−p) with the best uniform approximant p, giving the factor 2). The bound via S_L^2 (the radiation operator's singular values σ_ℓ^TE/TM with multiplicity 2ℓ+1) is specific to the thesis's far-field operator and **not found in the literature checked**. Nearest EM analogues: band-limitation / truncation error of radiated fields decaying superexponentially beyond ℓ ≈ ka (Bucci–Franceschetti 1987/1989, Hansen 1988). These are not stated as hyperinterpolation L^2 error bounds in terms of singular-value tails.
- Remark: for F = FF J with ||J|| ≤ 1, max over the class of ||F_>L||^2 equals max_{ℓ>L} σ^2 (Kolmogorov width of the ellipsoid). That part is the standard n-width/ellipsoid fact.

### Gaps
- Not checked: Bucci & Franceschetti, "On the spatial bandwidth of scattered fields", IEEE TAP 35(12) 1987, and "On the degrees of freedom of scattered fields", IEEE TAP 37(7) 1989 (truncation-error bounds); Hesse & Sloan, "Hyperinterpolation on the sphere", in *Frontiers in Interpolation and Approximation* (2006) (explicit aliasing/cut-off formulation?); Sloan & Womersley, "Constructive polynomial approximation on the sphere", J. Approx. Theory 103 (2000) 91–118.
- No source found that bounds hyperinterpolation error by Σ_{ℓ>L}(2ℓ+1)σ_ℓ^2 for images of a unit ball under a compact operator.

## Q6: File 24 – Sampling dictionary (columns K_L(·,p_q)θ̂_q, K_L(·,p_q)φ̂_q over all levels), lem:InterpolationDictionary, thm:SamplingDictionary (effective best M-term rate = ∞ = optimal exponent)

### Takeaway
Not found. No published result was found showing that a dictionary of (vector) reproducing-kernel translates at multilevel quadrature grids gives an optimal (infinite) effective best M-term rate for a class of far fields, or for any ellipsoid class on S^2.

### Cited Findings
- None directly. The ingredients are published:
  - The kernel-form hyperinterpolant (Q4: Sloan 1995; GLS 2011 eq. (3.9)).
  - The vector addition theorem for coefficient bounds (Q2: Plattner–Simons 2014 eqs. (24)–(25)).
  - [arXiv:2305.05863](https://arxiv.org/abs/2305.05863), [arXiv:1306.3201](https://arxiv.org/abs/1306.3201)

### Inferences
- lem:InterpolationDictionary is a direct rewriting of the hyperinterpolant: its coefficients are the weighted samples. This is the familiar remark that the hyperinterpolant is Σ_j w_j f(x_j) G_L(·, x_j). It is trivial and known in scalar form (from prior knowledge, not verified).
- thm:SamplingDictionary: appears to be new in this exact form (application of the Grohs / Bölcskei effective best M-term framework with polynomial depth search to far fields). The underlying mechanism (geometrically decaying semi-axes ⇒ superpolynomial decay) is generic.

### Gaps
- Searched: kernel/sinc dictionaries, best M-term with polynomial depth search, optimal exponent γ*, sampling-based dictionaries on the sphere. No hits linking these to far fields or VSH kernels. The framework sources were not re-verified this session: P. Grohs, "Optimally sparse data representations", in *Harmonic and Applied Analysis*, Birkhäuser 2015; H. Bölcskei, P. Grohs, G. Kutyniok, P. Petersen, "Optimal approximation with sparsely connected deep neural networks", SIAM J. Math. Data Sci. 1 (2019) 8–45 (definitions of effective best M-term rate and optimal exponent).
- Whether multilevel "needlet"/"spherical framelet" literature (Narcowich–Petrushev–Ward 2006, needlets; vector needlets by Geller–Marinucci 2010) contains an M-term optimality statement for analytic/entire classes was not checked.
