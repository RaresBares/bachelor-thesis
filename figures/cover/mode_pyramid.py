# Cover candidate 13, "Mode pyramid".
#
# The spherical harmonics Y_l^m (def:spherical_harmonics), one small sphere per
# degree l = 1..6 and order m = -l..l, in real form (cos(m phi) for m >= 0,
# sin(|m| phi) for m < 0), coloured blue (negative) - white - orange (positive).
# Row l has the 2l+1 modes of degree l, which belong to the same singular value
# of the far-field operator (thm:FFSingularValues).  All spheres have the same
# size and lie on a regular grid with the same spacing in both directions.
#
# Usage: python mode_pyramid.py mode_pyramid.png
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import sph_harm_y

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spheremath import W_CM, H_CM, DPI, BLUE, DEEP, ORANGE, hex2rgb

out = sys.argv[1] if len(sys.argv) > 1 else "mode_pyramid.png"

W, H = W_CM, H_CM
LMAX = 6
ELEV, AZ = np.radians(20), np.radians(-30)

# layout: row l (top: l = 1) with 2l+1 spheres, the same spacing in both
# directions and the same radius for all spheres
pitch = min((H - 0.4) / LMAX, (W - 0.6) / (2 * LMAX + 1))
r = 0.34 * pitch

cz, sz = np.cos(AZ), np.sin(AZ)
ce, se = np.cos(ELEV), np.sin(ELEV)
ROT = np.array([[1, 0, 0], [0, ce, -se], [0, se, ce]]) @ \
      np.array([[cz, -sz, 0], [sz, cz, 0], [0, 0, 1]])

n = 220
u = np.linspace(-1, 1, n)
U, V = np.meshgrid(u, u)
rho2 = U ** 2 + V ** 2
inside = rho2 < 1
q = np.stack([U, -np.sqrt(np.clip(1 - rho2, 0, 1)), V], axis=-1)
p = q @ ROT
TH = np.arccos(np.clip(p[..., 2], -1, 1))
PH = np.arctan2(p[..., 1], p[..., 0])
shade = 0.88 + 0.12 * np.sqrt(np.clip(1 - rho2, 0, 1))

neg, mid, pos = hex2rgb(BLUE), hex2rgb("#f7f7f7"), hex2rgb(ORANGE)


def colour(val):
    v = np.clip(val, -1, 1)[..., None]
    return np.where(v < 0, mid * (1 + v) - neg * v, mid * (1 - v) + pos * v)


fig = plt.figure(figsize=(W / 2.54, H / 2.54))
ax = fig.add_axes([0, 0, 1, 1])
ax.set_xlim(-W / 2, W / 2)
ax.set_ylim(-H / 2, H / 2)
ax.set_aspect("equal")
ax.axis("off")

c = np.linspace(0, 2 * np.pi, 200)
for l in range(1, LMAX + 1):
    y0 = (LMAX + 1) / 2 * pitch - l * pitch
    for m in range(-l, l + 1):
        x0 = m * pitch
        Y = sph_harm_y(l, abs(m), TH, PH)
        val = np.real(Y) if m >= 0 else np.imag(Y)
        val = val / np.max(np.abs(val[inside]))
        rgb = colour(val) * shade[..., None]
        rgba = np.concatenate([rgb, inside[..., None].astype(float)], axis=-1)
        ax.imshow(rgba, extent=(x0 - r, x0 + r, y0 - r, y0 + r), origin="lower",
                  interpolation="bilinear", zorder=2)
        ax.plot(x0 + r * np.cos(c), y0 + r * np.sin(c), color=DEEP, lw=0.35, zorder=3)

fig.patch.set_facecolor("white")
fig.savefig(out, dpi=DPI, facecolor="white")
