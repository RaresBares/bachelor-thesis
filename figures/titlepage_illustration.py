# Title page illustration: an antenna inside its source ball radiates waves
# outward; a glass measurement sphere around it carries the sampling grid.
# Usage: python titlepage_illustration.py titlepage_illustration.png
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

out = sys.argv[1]

BLUE, DEEP, ORANGE, GOLD = "#2a78d6", "#0d366b", "#eb6834", "#eda100"
W_CM, H_CM = 14.6, 6.4
H = 2.9                      # scene height in units of the sphere radius
W = H * W_CM / H_CM
NX, NY = 2920, 1280
x = np.linspace(-W / 2, W / 2, NX)
y = np.linspace(-H / 2, H / 2, NY)
X, Y = np.meshgrid(x, y)
R = np.hypot(X, Y)

def hex2rgb(h):
    return np.array([int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)])

img = np.ones((NY, NX, 4))
img[..., 3] = 0.0

def over(rgb, alpha):
    """Composite a colour layer with per-pixel alpha onto img."""
    a = np.clip(alpha, 0, 1)[..., None]
    rgb = np.broadcast_to(rgb, img[..., :3].shape)
    out_a = a + img[..., 3:] * (1 - a)
    img[..., :3] = (rgb * a + img[..., :3] * img[..., 3:] * (1 - a)) / np.maximum(out_a, 1e-9)
    img[..., 3:] = out_a

# --- Radiated wave field in the image plane (a few dipoles in the source ball)
rng = np.random.default_rng(21)
k = 2 * np.pi / 0.36
a_src = 0.34
field = np.zeros_like(X, dtype=complex)
for _ in range(4):
    p = rng.normal(size=2)
    p /= np.linalg.norm(p)
    c = rng.uniform(-1, 1, 2) * 0.8 * a_src
    dx, dy = X - c[0], Y - c[1]
    r = np.maximum(np.hypot(dx, dy), 0.05)
    sin_t = np.abs(dx * p[1] - dy * p[0]) / r        # dipole pattern sin(theta)
    field += (0.6 + 0.4 * sin_t) * np.exp(1j * (k * r + rng.uniform(0, 2 * np.pi))) / np.sqrt(r)
amp = np.abs(field) * np.sqrt(R + 0.3)
amp /= np.percentile(amp, 99)
v = np.real(field) / np.maximum(np.abs(field), 1e-9)   # unit-amplitude ripples
lobes = np.clip(amp, 0, 1) ** 1.6                       # radiation pattern
fade = np.exp(-((X / (0.40 * W)) ** 2 + (Y / (0.56 * H)) ** 2) ** 3) * lobes
fade *= np.clip((R - a_src) / 0.25, 0, 1)
inside = R < 1.0
fade = np.where(inside, 0.45 * fade, fade)            # seen through the glass
over(hex2rgb(BLUE), 0.75 * fade * np.clip(v, 0, 1) ** 1.5)
over(hex2rgb(ORANGE), 0.45 * fade * np.clip(-v, 0, 1) ** 1.5)

# --- Glass measurement sphere (radius 1)
nz = np.sqrt(np.clip(1 - R ** 2, 0, 1))
rim = (1 - nz) ** 2.5
light = np.array([-0.45, 0.55, 0.70])
light /= np.linalg.norm(light)
ndotl = (X * light[0] + Y * light[1] + nz * light[2])
half = light + np.array([0, 0, 1.0])
half /= np.linalg.norm(half)
spec = np.clip(X * half[0] + Y * half[1] + nz * half[2], 0, 1) ** 60
edge = np.clip((1 - R) * 400, 0, 1)
over(hex2rgb("#dbe9fb"), edge * (0.18 + 0.10 * np.clip(ndotl, 0, 1)))
over(hex2rgb(BLUE), edge * 0.55 * rim)
over(np.ones(3), edge * 0.9 * spec)

# --- Glowing source ball with the antenna
glow = np.exp(-(R / (1.25 * a_src)) ** 2)
over(hex2rgb(GOLD), 0.55 * glow)
core = np.clip((a_src - R) * 300, 0, 1)
shade = np.clip(0.55 + 0.45 * (-(X * 0.6) + Y * 0.8) / a_src, 0, 1)
over(hex2rgb(ORANGE), core * (0.55 + 0.35 * shade))
over(np.ones(3), core * np.exp(-((X + 0.11) ** 2 + (Y - 0.12) ** 2) / 0.006) * 0.8)

# --- Draw raster, then the vector overlays (grid, sample points, antenna)
fig = plt.figure(figsize=(W_CM / 2.54, H_CM / 2.54))
ax = fig.add_axes([0, 0, 1, 1])
ax.imshow(img, extent=(-W / 2, W / 2, -H / 2, H / 2), origin="lower", interpolation="bilinear")
ax.set_xlim(-W / 2, W / 2)
ax.set_ylim(-H / 2, H / 2)
ax.set_aspect("equal")
ax.axis("off")

tilt = np.deg2rad(22)                                  # view from slightly above
def project(theta, phi):
    px = np.sin(theta) * np.cos(phi)
    py = np.sin(theta) * np.sin(phi)
    pz = np.cos(theta)
    sy = pz * np.cos(tilt) - py * np.sin(tilt)
    sz = pz * np.sin(tilt) + py * np.cos(tilt)         # towards the viewer
    return px, sy, sz

L = 6
nodes, _ = np.polynomial.legendre.leggauss(L + 1)
thetas = np.arccos(nodes)
phis = 2 * np.pi * np.arange(2 * L + 1) / (2 * L + 1)

def draw_curve(theta, phi):
    px, py, pz = project(theta, phi)
    for front, lw, alpha in ((False, 0.35, 0.25), (True, 0.5, 0.65)):
        m = (pz >= 0) if front else (pz < 0)
        xs, ys = np.where(m, px, np.nan), np.where(m, py, np.nan)
        ax.plot(xs, ys, color=DEEP, lw=lw, alpha=alpha, solid_capstyle="round")

t = np.linspace(0, 2 * np.pi, 400)
for th in thetas:
    draw_curve(np.full_like(t, th), t)
s = np.linspace(1e-3, np.pi - 1e-3, 300)
for ph in phis:
    draw_curve(s, np.full_like(s, ph))

TH, PH = np.meshgrid(thetas, phis)
px, py, pz = project(TH.ravel(), PH.ravel())
back, front = pz < 0, pz >= 0
ax.scatter(px[back], py[back], s=3, color=DEEP, alpha=0.25, lw=0, zorder=3)
size = 6 + 10 * pz[front]
ax.scatter(px[front], py[front], s=size, color=DEEP, edgecolors="white",
           linewidths=0.6, zorder=4)

# Antenna: a short dipole (two rods with a feed gap) in the source ball
for sgn in (1, -1):
    ax.plot([0, 0], [sgn * 0.035, sgn * 0.24], color="#3b2a12", lw=2.4,
            solid_capstyle="round", zorder=5)
    ax.plot([0, 0], [sgn * 0.035, sgn * 0.24], color=GOLD, lw=1.2,
            solid_capstyle="round", zorder=6)
ax.add_patch(plt.Circle((0, 0), 0.022, color="#3b2a12", zorder=6))

fig.savefig(out, dpi=500, transparent=True)
