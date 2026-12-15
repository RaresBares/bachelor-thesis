# Shared mathematics for the cover candidates (numpy only; scipy.special for
# the spherical Bessel functions).  Everything follows the conventions of the
# thesis:
#   * spherical harmonics Y_l^m = N_lm P_l^m(cos theta) e^{i m phi} with the
#     Condon-Shortley phase                                (def:spherical_harmonics, eq:Ylm)
#   * vector spherical harmonics Psi_lm = grad_Omega Y_l^m,
#     Phi_lm = r x grad_Omega Y_l^m, normalized by sqrt(l(l+1))
#                                                          (def:vsh, eq:vsh, eq:vsh_normalized)
#     in the local basis (theta^, phi^)                    (eq:vsh_components)
#   * far fields F = sum_lm [a_lm PhiHat_lm + b_lm PsiHat_lm] (eq:VSHCoefficients)
#     whose coefficients are sigma_l^TE x_lm and sigma_l^TM y_lm
#                                                          (thm:FarFieldRepresentation,
#                                                           eq:FarFieldRepresentation)
#   * singular values sigma^TE_l = k sqrt(Z) ||M^reg_l||, sigma^TM_l = k sqrt(Z) ||N^reg_l||
#                                                          (thm:FFSingularValues, eq:FF_sv_TE/TM,
#                                                           eq:bg_M_vsh)
#   * Gauss-Legendre sampling points and weights            (def:SpherePoints, eq:SpherePoints)
#   * interpolation operator / vector sinc kernel           (def:InterpolationOperator,
#                                                           eq:InterpolationOperator,
#                                                           def:SincKernel, eq:SincKernel)
#
# Coefficients are stored as arrays c[l, m + L] of shape (L + 1, 2L + 1);
# the row l = 0 is unused (the VSH start at degree 1).
import numpy as np
from scipy.special import spherical_jn, spherical_yn

BLUE, DEEP, ORANGE, GOLD = "#2a78d6", "#0d366b", "#eb6834", "#eda100"
W_CM, H_CM = 14.6, 6.4
NX, NY = 2920, 1280
DPI = NX / (W_CM / 2.54)


def hex2rgb(h):
    return np.array([int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)])


# ---------------------------------------------------------------------------
# Associated Legendre functions and vector spherical harmonics
# ---------------------------------------------------------------------------
def _legendre_columns(L, m, ct, st):
    """Yield (l, Pbar_l^m, dPbar_l^m/dtheta) for l = max(m,1)..L.

    Pbar_l^m = N_lm P_l^m(cos theta) (Condon-Shortley phase, eq:Ylm).
    Derivative: dPbar_l^m/dtheta = (l cos(theta) Pbar_l^m
                 - sqrt((2l+1)/(2l-1) (l^2-m^2)) Pbar_{l-1}^m) / sin(theta).
    """
    # Pbar_m^m by the diagonal recursion
    p = np.full_like(ct, np.sqrt(1 / (4 * np.pi)))
    for k in range(1, m + 1):
        p = -np.sqrt((2 * k + 1) / (2 * k)) * st * p
    p_prev = np.zeros_like(ct)
    l = m
    while l <= L:
        if l >= 1:
            c = np.sqrt((2 * l + 1) / (2 * l - 1) * (l * l - m * m)) if l > m else 0.0
            dp = (l * ct * p - c * p_prev) / st
            yield l, p, dp
        # next degree
        l1 = l + 1
        a = np.sqrt((4 * l1 * l1 - 1) / (l1 * l1 - m * m))
        b = np.sqrt(((l1 - 1) ** 2 - m * m) / (4 * (l1 - 1) ** 2 - 1)) if l1 - 1 > m else 0.0
        p, p_prev = a * (ct * p - b * p_prev), p
        l = l1


def _angles(theta):
    ct = np.cos(theta)
    st = np.maximum(np.sin(theta), 1e-12)
    return ct, st


def synth_grid(a, b, theta, phi):
    """Far field sum_lm a_lm PhiHat_lm + b_lm PsiHat_lm on the grid theta x phi.

    theta, phi are 1-D arrays; returns (F_theta, F_phi) of shape (len(theta), len(phi)).
    PsiHat_lm = e^{im phi} (T theta^ + i M phi^),  PhiHat_lm = e^{im phi} (-i M theta^ + T phi^),
    T = dPbar/dtheta / sqrt(l(l+1)),  M = m Pbar / (sin(theta) sqrt(l(l+1)))   (eq:vsh_components)
    and PsiHat_{l,-m} = (-1)^m conj(PsiHat_lm), likewise for PhiHat           (eq:Ylm_conjugate)
    """
    L = a.shape[0] - 1
    ct, st = _angles(theta)
    nm = 2 * L + 1
    Gt = np.zeros((len(theta), nm), complex)
    Gp = np.zeros((len(theta), nm), complex)
    for m in range(0, L + 1):
        for l, p, dp in _legendre_columns(L, m, ct, st):
            nrm = np.sqrt(l * (l + 1))
            T, M = dp / nrm, m * p / st / nrm
            ap, bp = a[l, L + m], b[l, L + m]
            Gt[:, L + m] += bp * T - 1j * ap * M
            Gp[:, L + m] += 1j * bp * M + ap * T
            if m > 0:
                s = (-1) ** m
                an, bn = a[l, L - m], b[l, L - m]
                Gt[:, L - m] += s * (bn * T + 1j * an * M)
                Gp[:, L - m] += s * (-1j * bn * M + an * T)
    E = np.exp(1j * np.outer(np.arange(-L, L + 1), phi))
    return Gt @ E, Gp @ E


def synth_points(a, b, theta, phi):
    """Same as synth_grid, at arbitrary points (theta, phi of equal shape)."""
    L = a.shape[0] - 1
    shp = np.shape(theta)
    theta, phi = np.ravel(theta), np.ravel(phi)
    ct, st = _angles(theta)
    Ft = np.zeros(theta.shape, complex)
    Fp = np.zeros(theta.shape, complex)
    for m in range(0, L + 1):
        ep = np.exp(1j * m * phi)
        gt = np.zeros(theta.shape, complex); gp = np.zeros(theta.shape, complex)
        ht = np.zeros(theta.shape, complex); hp = np.zeros(theta.shape, complex)
        for l, p, dp in _legendre_columns(L, m, ct, st):
            nrm = np.sqrt(l * (l + 1))
            T, M = dp / nrm, m * p / st / nrm
            ap, bp = a[l, L + m], b[l, L + m]
            gt += bp * T - 1j * ap * M
            gp += 1j * bp * M + ap * T
            if m > 0:
                s = (-1) ** m
                an, bn = a[l, L - m], b[l, L - m]
                ht += s * (bn * T + 1j * an * M)
                hp += s * (-1j * bn * M + an * T)
        Ft += gt * ep + ht * np.conj(ep)
        Fp += gp * ep + hp * np.conj(ep)
    return Ft.reshape(shp), Fp.reshape(shp)


def vsh_table(L, theta, phi):
    """Values of all PhiHat_lm, PsiHat_lm (1<=l<=L) at a few points.

    Returns dict (l, m) -> (PhiT, PhiP, PsiT, PsiP), each an array over the points.
    """
    theta, phi = np.ravel(theta), np.ravel(phi)
    ct, st = _angles(theta)
    out = {}
    for m in range(0, L + 1):
        ep = np.exp(1j * m * phi)
        for l, p, dp in _legendre_columns(L, m, ct, st):
            nrm = np.sqrt(l * (l + 1))
            T, M = dp / nrm, m * p / st / nrm
            psi_t, psi_p = T * ep, 1j * M * ep
            phi_t, phi_p = -1j * M * ep, T * ep
            out[(l, m)] = (phi_t, phi_p, psi_t, psi_p)
            if m > 0:
                s = (-1) ** m
                out[(l, -m)] = tuple(s * np.conj(v) for v in (phi_t, phi_p, psi_t, psi_p))
    return out


# ---------------------------------------------------------------------------
# Sampling points, interpolation, sinc kernel
# ---------------------------------------------------------------------------
def sphere_points(L):
    """Sampling points and weights of def:SpherePoints (eq:SpherePoints).

    Returns theta_q, phi_q, w_q (flattened, i outer, k inner) and the
    polar angles theta_i."""
    t, lam = np.polynomial.legendre.leggauss(L + 1)
    th_i = np.arccos(t)
    ph_k = 2 * np.pi * np.arange(2 * L + 1) / (2 * L + 1)
    TH, PH = np.meshgrid(th_i, ph_k, indexing="ij")
    W = np.outer(lam, np.full(2 * L + 1, 2 * np.pi / (2 * L + 1)))
    return TH.ravel(), PH.ravel(), W.ravel(), th_i


def interpolation_coefficients(L, Gt, Gp, theta_q, phi_q, w_q):
    """Coefficients of the interpolant I_L G (eq:InterpolationOperator):
    I_L G = sum_q w_q K_L(., p_q) G(p_q) = sum_lm [a~_lm PhiHat_lm + b~_lm PsiHat_lm]
    with a~_lm = sum_q w_q PhiHat_lm(p_q)^H G(p_q), b~ likewise (eq:SincKernel)."""
    tab = vsh_table(L, theta_q, phi_q)
    a = np.zeros((L + 1, 2 * L + 1), complex)
    b = np.zeros_like(a)
    for (l, m), (pt, pp, st_, sp) in tab.items():
        a[l, L + m] = np.sum(w_q * (np.conj(pt) * Gt + np.conj(pp) * Gp))
        b[l, L + m] = np.sum(w_q * (np.conj(st_) * Gt + np.conj(sp) * Gp))
    return a, b


def sinc_column_coefficients(L, theta_s, phi_s, which="theta"):
    """Coefficients of d_{L,q}(r) = K_L(r, s) e_s, e_s = theta^ or phi^ at s
    (eq:SamplingDictionary): a_lm = conj(PhiHat_lm(s)) . e_s, b_lm likewise."""
    tab = vsh_table(L, np.array([theta_s]), np.array([phi_s]))
    a = np.zeros((L + 1, 2 * L + 1), complex)
    b = np.zeros_like(a)
    j = 0 if which == "theta" else 1
    for (l, m), v in tab.items():
        a[l, L + m] = np.conj(v[j][0])
        b[l, L + m] = np.conj(v[2 + j][0])
    return a, b


# ---------------------------------------------------------------------------
# Singular values and random far fields
# ---------------------------------------------------------------------------
def singular_values(Lmax, ka, n=4000):
    """sigma^TE_l, sigma^TM_l (k = 1, Z = 1, a = ka) for l = 1..Lmax.

    ||M^reg_l||^2 = int_0^a j_l(r)^2 r^2 dr                    (eq:bg_M_vsh)
    ||N^reg_l||^2 = int_0^a [((x j_l)'/x)^2 + l(l+1) (j_l/x)^2] r^2 dr
    """
    r = (np.arange(n) + 0.5) / n * ka
    dr = ka / n
    te, tm = np.zeros(Lmax + 1), np.zeros(Lmax + 1)
    for l in range(1, Lmax + 1):
        j = spherical_jn(l, r)
        jm = spherical_jn(l - 1, r)
        te[l] = np.sqrt(np.sum(j ** 2 * r ** 2) * dr)
        tm[l] = np.sqrt(np.sum(((jm - l * j / r) ** 2 + l * (l + 1) * (j / r) ** 2) * r ** 2) * dr)
    return te, tm


def random_far_field(Lmax, ka, seed):
    """Coefficients a_lm = sigma^TE_l x_lm, b_lm = sigma^TM_l y_lm of a far field
    (eq:FarFieldRepresentation) with random current coordinates x, y of unit
    total norm (eq:Bessel_coefficients)."""
    rng = np.random.default_rng(seed)
    te, tm = singular_values(Lmax, ka)
    shape = (Lmax + 1, 2 * Lmax + 1)
    x = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    y = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    mask = np.zeros(shape, bool)
    for l in range(1, Lmax + 1):
        mask[l, Lmax - l:Lmax + l + 1] = True
    x[~mask] = 0
    y[~mask] = 0
    nrm = np.sqrt(np.sum(abs(x) ** 2 + abs(y) ** 2))
    x, y = x / nrm, y / nrm
    return te[:, None] * x, tm[:, None] * y


def truncate(a, b, L):
    """Band-limited projection F_{<=L} (def:FarFieldTail): drop degrees > L."""
    a2, b2 = a.copy(), b.copy()
    a2[L + 1:] = 0
    b2[L + 1:] = 0
    return a2, b2


def hankel1(l, x):
    """Spherical Hankel function h_l^(1) = j_l + i y_l (eq:hankel)."""
    return spherical_jn(l, x) + 1j * spherical_yn(l, x)


def interpolation_coefficients_grid(L, Gt, Gp):
    """Same as interpolation_coefficients, for G given on the whole grid of
    sampling points (arrays of shape (L+1, 2L+1), row i = theta_i, column
    k = phi_k), evaluated with a DFT over the azimuths:
      a~_lm = sum_i lambda_i [ i M G^theta_i(m) + T G^phi_i(m) ],
      b~_lm = sum_i lambda_i [ T G^theta_i(m) - i M G^phi_i(m) ],
      G_i(m) = 2pi/(2L+1) sum_k e^{-i m phi_k} G_ik,
    and PhiHat_{l,-m} = (-1)^m conj(PhiHat_lm) for the negative orders."""
    t, lam = np.polynomial.legendre.leggauss(L + 1)
    th = np.arccos(t)
    n = 2 * L + 1
    # DFT: index m (mod n) -> sum_k e^{-2 pi i m k / n} G_ik
    Dt = np.fft.fft(Gt, axis=1) * (2 * np.pi / n)
    Dp = np.fft.fft(Gp, axis=1) * (2 * np.pi / n)
    ct, st = _angles(th)
    a = np.zeros((L + 1, n), complex)
    b = np.zeros_like(a)
    for m in range(0, L + 1):
        gtp, gpp = Dt[:, m % n], Dp[:, m % n]
        gtn, gpn = Dt[:, (-m) % n], Dp[:, (-m) % n]
        for l, p, dp in _legendre_columns(L, m, ct, st):
            nrm = np.sqrt(l * (l + 1))
            T, M = dp / nrm, m * p / st / nrm
            a[l, L + m] = np.sum(lam * (1j * M * gtp + T * gpp))
            b[l, L + m] = np.sum(lam * (T * gtp - 1j * M * gpp))
            if m > 0:
                s = (-1) ** m
                a[l, L - m] = s * np.sum(lam * (-1j * M * gtn + T * gpn))
                b[l, L - m] = s * np.sum(lam * (T * gtn + 1j * M * gpn))
    return a, b
