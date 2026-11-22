# Are the results in files 08–11 and 25 already known? (entropy, optimal exponent, best M-term approximation of EM far fields)

Scope: for each result in proofs/08, 09, 10, 11, 25, is the statement (not just the technique) published, where, and in what form?
Notation as in the thesis: L(eps,C) = minimax code length, N(eps;C) = covering number with centers in C, gamma*(C) = optimal exponent, gamma*,eff(C,D) = effective best M-term rate.
Verification status: "[verified]" means I read the statement in the source during this research. "[not verified online]" means it comes from memory or a secondary citation and must be checked before it is cited.

## Q1 – File 08: code length vs. covering number (Lem CodeLengthUpper, Lem CodeLengthLower, Cor CodeLengthCovering) and ellipsoid entropy (Lem EllipsoidLower, Lem EllipsoidUpper, Cor EllipsoidEntropy)

### Takeaway
- **Code-length sandwich.** The definitions (L(eps,C), gamma*(C)) are word for word those of Bölcskei–Grohs–Kutyniok–Petersen 2019 and Elbrächter–Perekrestenko–Grohs–Bölcskei 2021 (Def. IV.1).
- Both directions of the sandwich appear in that literature, but only in prose, not as a lemma with explicit constants.
  - **Lower bound.** Elbrächter et al. say that every length-L code "induces an eps-covering with at most 2^L balls". Their ball centers D(E(f)) are not required to lie in C. The thesis needs centers in C, so it has 2eps. That is a minor refinement of their remark.
  - **Upper bound.** Encoding the index of a covering ball is the classical Kolmogorov–Tikhomirov "bits = log of covering number" identification.
  - **Status.** The two-sided inequality log N(2eps) <= L(eps) <= 1 + log N(eps) is folklore. I found no source that states exactly this inequality as a numbered result.
- **Ellipsoid lower bound** (log N >= sum over sigma_n > eps of log(sigma_n/eps)). This is the classical volume bound. It is the leading term in Dumer–Pinsker–Prelov 2004 (asymptotically tight) and is closely related to Carl's two-sided formula for entropy numbers of diagonal operators.
- **Ellipsoid upper bound** (n(eps/4)·log(4 sqrt(n) sigma_1/eps + 1)). This exact form was not found. It is a crude grid bound, and known results are sharper.
  - Carl 1981: the formula for entropy numbers of diagonal operators. It is equivalent up to constants to log N ≍ sum log(sigma_n/eps).
  - Dumer–Pinsker–Prelov 2004, Graf–Luschgy 2004, Allard–Bölcskei 2024/25: sharp asymptotics.

### Cited Findings
**Code length (Elbrächter et al. 2021)**
- Elbrächter, Perekrestenko, Grohs, Bölcskei, "Deep Neural Network Approximation Theory", IEEE Trans. Inf. Theory 67(5), 2021, arXiv:1901.02220. [verified]
  - Def. IV.1: L(eps,C) := min{l in N : exists (E,D) in E^l × D^l with sup_{f in C} ||D(E(f)) − f|| <= eps}, and gamma*(C) := sup{gamma in R : L(eps,C) in O(eps^{-1/gamma})}.
  - Remark IV.2: equivalent form via eps(L).
  - Section IV.B, "Metric entropy": "almost exclusively of review nature", following Wainwright, *High-Dimensional Statistics*, Ch. 5.
  - Def. IV.3: covering number with centers in C. — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220)
- Same paper, Section V (end), quote: "every length-L(eps,C) encoder-decoder pair induces an eps-covering of C with at most 2^{L(eps,C)} balls (and ball centers {D(E(f))}_{f in C})". This is used to argue that C must be totally bounded. It is the lower direction of the thesis's Lemma CodeLengthLower, with centers outside C, so the factor 2 is not needed there. — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220) [verified]
- Same paper, after Lemma IV.6: "The optimal exponent is hence a crude measure of growth insensitive to log-factors". This states only informally that log N(eps) ≍ eps^{-1/gamma} corresponds to gamma*. There is no formal two-sided lemma. — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220) [verified]

**Code length (Donoho 2002)**
- Donoho, "Emerging applications of geometric multiscale analysis", Proc. ICM 2002, arXiv:math/0212395. It states that the minimal number of bits needed to represent every f in F within L2 error eps is the Kolmogorov eps-entropy. This is again a prose identification without the factor-2 bookkeeping. — [arXiv:math/0212395](https://arxiv.org/pdf/math/0212395) (seen only as a search snippet; [not verified online] in full)

**Ellipsoid entropy**
- Dumer, Pinsker, Prelov, "On coverings of ellipsoids in Euclidean spaces", IEEE Trans. Inf. Theory 50(10):2348–2356, 2004, DOI 10.1109/TIT.2004.834759.
  - Per the abstract, it gives a tight asymptotic bound on the eps-entropy of ellipsoids of arbitrary dimension, except very oblong ones.
  - The bound is given by the volume of the sub-ellipsoid formed by the axes whose diameter exceeds 2eps, i.e. ≈ sum over a_i > eps of log(a_i/eps).
  - This is the asymptotic counterpart of the thesis's Lemma EllipsoidLower and Cor EllipsoidEntropy. — [record](https://search.isc.ac/inventory/49/1114703.htm), [researchr](https://researchr.org/publication/DumerPP04-0)
- Graf, Luschgy, "Sharp asymptotics of the metric entropy for ellipsoids", J. Complexity 20(6):876–882, 2004. Sharp asymptotics for ellipsoids with regularly varying semi-axes. Author order differs between sources. — [Luschgy publication list](https://www.uni-trier.de/universitaet/fachbereiche-faecher/fachbereich-iv/fachbereich-iv/emeriti/pensionaere/standard-titel-1), [FoCM 2023 abstract](https://focm2023.pages.math.cnrs.fr/files/confirmed/II7-04507-Allard.pdf)
- Carl, "Entropy numbers of diagonal operators with an application to eigenvalue problems", J. Approx. Theory 32 (1981) 135–150.
  - Two-sided formula: e_n(D_sigma) ≍ sup_k 2^{-n/k}(sigma_1···sigma_k)^{1/k}, for sigma decreasing, D_sigma: l_p → l_p.
  - Kühn (Georgian Math. J. 8(2), 2001) gives an explicit version: e_{k+1}(D) lies between sup_n 2^{-k/n}(sigma_1···sigma_n)^{1/n} and 6 times that. For complex scalars the factor is 2^{-k/(2n)}.
  - Inverting this gives log N(eps) ≍ sum over sigma_n > c·eps of log(sigma_n/eps). That is the thesis's two-sided Cor EllipsoidEntropy with different constants. — [Kühn GMJ 2001](https://emis.univie.ac.at/journals/GMJ/vol8/v8n2-9.pdf), [arXiv:2510.23213](https://arxiv.org/pdf/2510.23213)
- Allard, Bölcskei, "Ellipsoid methods for metric entropy computation", arXiv:2405.11066 (2024). [verified via HTML]
  - Thm 4 / Thm 5: non-asymptotic two-sided bounds for finite-dimensional ellipsoids in l_p/l_q via volume ratios. Lemma 3 cites "[6, Lemma 5.7]", i.e. the Wainwright volume lemma.
  - Def. 7 / Thm 9: sharp asymptotics for infinite-dimensional ellipsoids with mu_n = c0·exp(−ln2·psi(n)), assuming psi(t)/t is non-decreasing.
  - Cor. 12: psi linear gives H ~ (α/2c) log^2(1/eps).
  - Cor. 14: psi(t) = ct(log t − c') gives H ~ α log^2(1/eps)/(2c log log(1/eps)).
  - They claim Thm 9 "does not seem to have been characterized before in the literature". — [arXiv:2405.11066](https://arxiv.org/html/2405.11066v1)
- Allard, Bölcskei, "Metric entropy of ellipsoids in Banach spaces: techniques and precise asymptotics", arXiv:2504.18321 (2025). Described as the first exact characterization for polynomially decaying semi-axes. — [arXiv:2504.18321](https://arxiv.org/html/2504.18321v1)
- Prosser, "The eps-entropy and eps-capacity of certain time-varying channels", J. Math. Anal. Appl. 16 (1966) 553–573. Classical computation of the entropy of ellipsoids in Hilbert space. Elbrächter et al. cite it, together with Wainwright, for the covering/packing lemma. — [arXiv:1901.02220 ref. [63]](https://arxiv.org/abs/1901.02220) (content of Prosser [not verified online])

### Inferences
**Code length**
- Lem CodeLengthUpper and Lem CodeLengthLower are not "new results". They are explicit versions of a remark in Elbrächter et al. 2021, Section V (lower direction, with D(E(f)) as centers) and of the classical Kolmogorov–Tikhomirov bits↔covering identification.
- The precise form with 2eps, needed because the centers must lie in C, was not found stated anywhere.
- Suggested citation: "cf. Elbrächter et al. 2021, Sec. IV–V; Kolmogorov–Tikhomirov 1959".

**Ellipsoid entropy**
- Lem EllipsoidLower is the standard volume lower bound (≈ Dumer–Pinsker–Prelov 2004; Carl 1981 lower half).
- Lem EllipsoidUpper in exactly this form was not found. Equivalent-up-to-constants upper bounds follow from Carl 1981 / Kühn 2001.
- For the thesis (exponents only) it suffices to cite Carl 1981 or Dumer–Pinsker–Prelov 2004 as "known in sharper form".

### Gaps
- Not found: an exact published statement "log N(2eps;C) <= L(eps,C) <= 1 + log N(eps;C)". Searched Elbrächter et al. 2021 full text (grep: covering, entropy, code length), Donoho 2002 (snippet only), and a Google-type search for Grohs 2015. Could not access Grohs, "Optimally sparse data representations", in *Harmonic and Applied Analysis*, ANHA, Springer 2015, pp. 199–248, DOI 10.1007/978-3-319-18863-8_5. It may contain such a lemma and should be checked in a library.
- Not checked (no access): the exact theorem numbers in Kolmogorov–Tikhomirov 1959 (Uspekhi Mat. Nauk 14(2):3–86) and in Lorentz–Golitschek–Makovoz 1996 (*Constructive Approximation: Advanced Problems*, Ch. 15) for ellipsoids. Also not checked: Mityagin 1961, Edmunds–Triebel 1996 Sec. 3.2, Carl–Stephani 1990 (*Entropy, Compactness and the Approximation of Operators*), and Luschgy–Pagès 2004 (JFA).
- Wainwright, *High-Dimensional Statistics* (2019), Ch. 5, likely contains an ellipsoid example or exercise ([not verified online]).

## Q2 – File 09: explicit Bessel/Hankel bounds (Lem BesselBounds, Lem HankelBounds, Prop FFSingularValueBounds, Cor FFSingularValuesGeometric)

### Takeaway
- **Lem BesselBounds (i)** is DLMF 10.14.4 (with e^{|Im z|} = 1 for real x), rewritten via j_l = sqrt(pi/(2x)) J_{l+1/2}. This is "known" as a direct special case.
- **Lem HankelBounds (i), lower half** (|h_l(x)| >= (2l−1)!!/x^{l+1}) is the last term of DLMF 10.49.18 (all terms positive). It is an immediate consequence of a published identity. I found no source that states it as an inequality.
- **Not found:** the upper bound with e^{2x^2}, the lower bound j_l >= ½ x^l/(2l+1)!! for x^2 <= 2l+3, and the derivative bounds. They follow by elementary series arguments. Colton–Kress state only the n→∞ asymptotic forms.
- Superexponential decay of the far-field singular values of balls is generally known in the inverse-source literature. I found no 3D vector-valued statement with these explicit constants.

### Cited Findings
- DLMF 10.14.4: |J_ν(z)| <= |z/2|^ν e^{|Im z|}/Γ(ν+1), for ν >= −1/2. This confirms the equation number in the thesis. — [DLMF §10.14](https://dlmf.nist.gov/10.14) [verified]
- DLMF 10.49.18: j_n(z)^2 + y_n(z)^2 = sum_{k=0}^n s_k(n+½)/z^{2k+2}, with s_k(n+½) = (2k)!(n+k)!/(2^{2k}(k!)^2(n−k)!) defined in **10.49.17**.
  - This confirms the formula used in the thesis.
  - The thesis's "Open questions" line says "10.49 sum formula" and the proof cites 10.49.18. Both are correct; the coefficient definition is 10.49.17. — [DLMF §10.49](https://dlmf.nist.gov/10.49) [verified]
- Griesmaier, Sylvester, "Uncertainty principles for inverse source problems, far field splitting and data completion", arXiv:1607.05678 (2016), published in SIAM J. Appl. Math. 2017 ([journal not verified online]).
  - It treats far fields of sources in two-dimensional free space.
  - It defines a truncation index N(R,P,p) such that far fields of limited-power sources supported in B_R are approximated by Fourier modes up to N.
  - It is a 2D scalar analogue of the "far field is effectively finite-dimensional" statement in the thesis. — [arXiv:1607.05678](https://arxiv.org/pdf/1607.05678); [Griesmaier, Far field splitting](https://ianm.math.kit.edu/downloads/rg-ip/griesmaier/farfieldsplitting.pdf)
- Gustafsson et al., "Degrees of freedom for radiating systems", arXiv:2404.08976 (2024).
  - There are N = 2L(L+2) spherical modes up to order L. This is the same count as Def VSHDictionary in file 11.
  - Modes of order L > ka become increasingly reactive, so the number of degrees of freedom is ≈ 2(ka)^2 + … for a sphere.
  - It also notes there is no sharp cutoff between propagating and evanescent modes on a sphere. — [arXiv:2404.08976](https://ar5iv.labs.arxiv.org/html/2404.08976)

### Inferences
- **Lem BesselBounds (i).** Cite as "DLMF 10.14.4 with 10.47.3". This is a special case, not a new result.
- **Lem BesselBounds (ii)** (lower bound by the alternating series) and **(iii)** (derivative). Elementary and probably appear as auxiliary estimates in many papers. No exact published statement found.
- **Lem HankelBounds (i), lower half.** Immediate from DLMF 10.49.18.
- **Lem HankelBounds (i), upper half** (e^{2x^2}) and **(ii)**. Not found; probably new as stated, but trivial.
- **Prop FFSingularValueBounds / Cor FFSingularValuesGeometric.** The qualitative superexponential decay σ_l ~ (ka)^l/(2l+1)!! is the well-known "spectrum is low-pass beyond l ≈ ka" fact. The thesis adds explicit constants valid for all l.

### Gaps
- Not verified online: Colton–Kress, *Inverse Acoustic and Electromagnetic Scattering Theory* (3rd ed. 2013 / 4th ed. 2019), Sec. 2.4. As I recall, it gives j_n(z) = z^n/(2n+1)!!(1+O(1/n)) and h_n^{(1)}(z) = (2n−1)!!/(i z^{n+1})(1+O(1/n)) as n→∞, uniformly on compact sets. That is asymptotic only; the equation numbers are to be checked.
- Not checked:
  - Watson, *Treatise*, Sec. 3.31 (inequalities for J_ν).
  - Abramowitz–Stegun 9.1.62 (believed to be the same as DLMF 10.14.4).
  - Landau 2000, J. London Math. Soc. 61, "Bessel functions: monotonicity and bounds". Its bounds are of type |J_ν(x)| <= b ν^{-1/3} and c x^{-1/3}, i.e. not of the small-argument power type used here [not verified online].
- Not checked: explicit singular values of the 3D electromagnetic volume-current-to-far-field operator for a ball. Candidates: Marengo–Devaney 1999 (IEEE TAP 47(2)) on the EM inverse source problem; Ehrenborg–Gustafsson on MIMO / degrees of freedom. These belong to the file defining thm:FFSingularValues, which is outside this scope.

## Q3 – File 10: Thm OptimalExponentFF (far-field class compact, L(eps) = O(log^3(1/eps)), gamma* = infinity)

### Takeaway
- **Not found:** an explicit statement "gamma* = infinity" or "Kolmogorov eps-entropy = O(log^3(1/eps))" for the class of EM far fields of unit-norm currents in a ball.
- **Closest published results:**
  - Kolmogorov–Tikhomirov / Vitushkin entropy of analytic and entire functions: log^2(1/eps) in 1D; log^2/loglog for exponential type.
  - Allard–Bölcskei 2024 Thm 9 / Cor 14: sharp asymptotics for superexponential semi-axes, but 1D index growth only.
  - Bucci–Franceschetti / Migliore degrees-of-freedom theory, which links the degrees of freedom of the field to Kolmogorov eps-entropy, but without a log^3 law.
- By my own derivation (see Inferences), the thesis's O(log^3) is a correct upper bound but not sharp. The true order is log^3(1/eps)/(log log(1/eps))^2.

### Cited Findings
- Allard–Bölcskei 2024, Thm 20: analytic functions bounded on a disk, H = log^2(1/eps)/log(r'/r) + lower-order terms. They give Vitushkin's result as the benchmark [2, Ch. 10, Thm 4].
- Same paper, Thm 24 / Cor 25: entire functions of exponential type. Lambert-W bounds; the classical result is H ~ log^2(1/eps)/log log(1/eps) (Kolmogorov–Tikhomirov, cited as [16, Ch. 7, Thm XX]).
- Same paper, Cor 14: superexponential semi-axes μ_n = c0·2^{−ct(log t − c')} give H ~ α log^2(1/eps)/(2c log log(1/eps)).
- All applications in that paper are one-dimensional (disk, strip, exponential type). There are no spherical harmonics and no multivariate case.
- In Allard–Bölcskei's framework, psi(t)/t must be non-decreasing. For a far-field-type sequence on S^2, with multiplicity ~ l, n ~ l^2 and σ ~ e^{-l log l}, one gets psi(n) ~ sqrt(n) log n. That violates the condition, so their Thm 9 does not directly cover the far-field class. — [arXiv:2405.11066](https://arxiv.org/html/2405.11066v1) [verified]
- Bucci–Franceschetti / Migliore line of work: in the framework of Kolmogorov's eps-entropy and eps-capacity, the number of degrees of freedom (NDF) of a radiated field is linked to the number of eps-distinguishable messages.
  - For unbounded observation domains, NDF∞ = 4X_s/λ + 1 (a 1D/2D-type formula).
  - The eps-entropy-based count cannot exceed the NDF in that setting.
  - No log^3 law is stated. — [URSI EMTS 2025, paper 265](https://www.ursi.org/proceedings/commission/ComB/EMTS/2025/papers/265.pdf); [Migliore review, iris.unicas.it](https://iris.unicas.it/handle/11580/120644)
- Franceschetti, *Wave Theory of Information*, Cambridge UP, Nov. 2017, ISBN 9781107022317. It covers entropy, capacity, rate distortion and degrees of freedom of band-limited radiation, with stochastic and deterministic approaches. The table of contents and index could not be checked for a sphere/log^3 result. — [Cambridge](https://www.cambridge.org/core/books/abs/wave-theory-of-information/bibliography/FF1FD28F970C5CAFA1966691DDE4D3D5), [index pdf](https://assets.cambridge.org/97811070/22317/index/9781107022317_index.pdf)
- A 2025 paper on deterministic vs. stochastic EM information theory notes that results on Kolmogorov eps-entropy for (stochastic) EM fields are "relatively scarce". — [arXiv:2508.16601](https://arxiv.org/pdf/2508.16601)
- Elbrächter et al. 2021: gamma* is "insensitive to log-factors". Their Table 1 lists only finite-exponent classes (Besov, modulation spaces, cartoons). There is no example with gamma* = infinity, apart from the remark that gamma*(C,D) = ∞ for dense dictionaries without search restriction. — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220) [verified]

### Inferences
- **Sharp order (my own derivation).** Plug σ_l ≈ (ka)^l/(2l+1)!! ≈ e^{-l log l} with multiplicity 2(2l+1) into the thesis's own two-sided Cor EllipsoidEntropy.
  - The number of semi-axes > eps is n(eps) ≍ L(eps)^2 with L(eps) ≍ log(1/eps)/log log(1/eps).
  - Then log N(eps) ≍ L^2 log(1/eps) ≍ log^3(1/eps)/(log log(1/eps))^2.
  - So the thesis's O(log^3) and "O(log^2) directions" are correct but not tight. The thesis could add "(in fact Θ(log^3/(loglog)^2))".
  - This mirrors the classical Kolmogorov–Tikhomirov pattern, log^{d+1} for analytic and log^{d+1}/(loglog)^d for entire functions in d variables. Here d = 2, the sphere ([not verified online] for the exact KT statements).
- "gamma*(far fields) = infinity" is a trivial consequence of polylogarithmic entropy. Any class with log N(eps) = O(polylog(1/eps)) has gamma* = infinity. The statement appears to be unpublished for EM far fields specifically, but it would not be considered a significant new result.

### Gaps
- Not found: a publication computing the Kolmogorov eps-entropy (or minimax code length) of the far-field class of a ball, in either 2D or 3D, scalar or vector.
- Searches done:
  - "Kolmogorov epsilon-entropy electromagnetic field radiated sphere degrees of freedom"
  - "epsilon-entropy far field radiated by sources in a sphere spherical wave expansion…"
  - "Franceschetti Wave Theory of Information Kolmogorov epsilon-entropy radiating sphere spherical harmonics"
  - "Kolmogorov entropy solutions Helmholtz equation ball radiating fields metric entropy scattering far field operator singular values"
- Not accessible, should be checked:
  - Franceschetti 2017 book, chapters on "Kolmogorov's eps-entropy" and "degrees of freedom".
  - Lim & Franceschetti, "Information without rolling dice", IEEE TIT 63(3), 2017, on the eps-entropy of band-limited signals ([not verified online]).
  - Bucci & Franceschetti, IEEE TAP 1987 and 1989.
  - Migliore, IEEE TAP 2006/2008.

## Q4 – File 11 (Thm EffectiveExponentFF: gamma*,eff(far fields, VSH) = infinity = gamma*, VSH optimal) and File 25 (Lem ExponentCombinedClasses: gamma* of union and sum = min)

### Takeaway
- **File 11.** Not found in the literature. The framework is published: Def. V.2 (effective best M-term rate with polynomial-depth search and polynomially bounded coefficients) and Thm V.3 (gamma*,eff <= gamma*) in Elbrächter et al. 2021 and Grohs 2015, going back to Donoho 1993/1996. Its specific application to far fields and the VSH dictionary was not found anywhere. The ingredient, exponential convergence of truncated spherical wave expansions, is well known in antenna theory, e.g. the N ≈ ka + correction truncation rule.
- **File 25.** Not found as a stated lemma in the optimal-exponent framework.
  - **Union.** Equivalent to N(eps; A∪B) <= N(eps;A) + N(eps;B), which is standard.
  - **Sum.** Equivalent to N(eps1+eps2; A+B) <= N(eps1;A)·N(eps2;B), also standard.
  - The closest published analogue is the additivity of entropy numbers, e_{m+n−1}(S+T) <= e_m(S) + e_n(T) (Carl–Stephani 1990; Edmunds–Triebel 1996) [not verified online].

### Cited Findings
- Elbrächter et al. 2021, Def. V.2 and the subsequent discussion. [verified]
  - Def. V.2: ε^π_{C,D}(M) := sup_{f∈C} inf over I ⊆ {1,…,π(M)} with |I| = M and |c_i| <= π(M) of ||f − Σ c_i φ_i||, and gamma*,eff(C,D) := sup{gamma >= 0 : exists polynomial π with ε^π(M) ∈ O(M^{-γ})}.
  - It is identical to the thesis's def:effective_exponent, including the coefficient bound |c_i| <= π(M).
  - Elbrächter et al. remark that this coefficient bound is "not present in [14] (Donoho 1993), [60] (Grohs 2015)".
  - Thm V.3 ([14],[60]): gamma*,eff(C,D) <= gamma*(C).
  - Def. V.4: C is optimally representable by D if equality holds. This is identical to the thesis's def:optimal_dictionary. — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220)
- Same paper: for dense dictionaries without search restriction, gamma*(C,D) = ∞. This motivates the polynomial-depth search ("as introduced by Donoho in [15]", i.e. Donoho, "Unconditional bases and bit-level compression", ACHA 3, 1996). — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220) [verified]
- Spherical-mode truncation in antenna theory. For a relative error eps outside the minimum sphere, the required mode order is 𝔑 ≈ ka[1 + ½(−3 ln eps/ka)^{2/3}]. Modes with order > ka have rapidly growing Hankel functions, so their coefficients are negligible. This is an engineering version of the exponential truncation error in Thm EffectiveExponentFF (snippet seen in search). — [arXiv:1910.08113](https://arxiv.org/pdf/1910.08113)
- Gustafsson et al. 2024: N = 2L(L+2) vector spherical modes up to order L, the same count as the thesis's Def VSHDictionary. — [arXiv:2404.08976](https://ar5iv.labs.arxiv.org/html/2404.08976)
- In the full text of Elbrächter et al., a grep for "union" or for sums of classes found no union/sum statement. — [arXiv:1901.02220](https://arxiv.org/abs/1901.02220) [verified]

### Inferences
- **Thm EffectiveExponentFF.** A new but immediate application of the published framework (Elbrächter et al. 2021 Def. V.2–V.4; Grohs 2015) to a class that is not among the published examples, all of which have finite exponents.
  - The thesis's own open remark is correct. Any dictionary that approximates this class superpolynomially fast gives infinity, so "VSH optimal" is weak information in this framework. That is consistent with Elbrächter et al. describing gamma* as "a crude measure insensitive to log-factors".
- **Lem ExponentCombinedClasses.** Folklore. A citable route is to state the two covering-number inequalities for unions and Minkowski sums, which are elementary, and then to note that they hold equally for L(eps,·). I found no source to cite for the exact min-rule.

### Gaps
- Not found: "gamma*,eff = ∞", "VSH optimal" or "optimally representable" for far fields or spherical harmonics in any paper.
- Not found: a min-rule for gamma*(C1 ∪ C2) or gamma*(C1 + C2).
- Searched: Elbrächter et al. full text (grep), "Grohs Optimally sparse data representations 2015 optimal exponent minimax code length Kolmogorov entropy lemma" (only abstract/biblio found).
- The Grohs 2015 chapter (DOI 10.1007/978-3-319-18863-8_5) was not accessible. It is the most likely place for elementary properties of gamma*, and should be checked.
- The exact lemma numbers for entropy-number additivity in Carl–Stephani 1990 (Ch. 1) and Edmunds–Triebel 1996 (Sec. 1.3) were not verified.
