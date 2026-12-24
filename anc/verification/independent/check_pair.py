#!/usr/bin/env python
"""Independent numerical check of the auxiliary function, from the definition of h only.
Shares no code with the verifiers or generators and does not use the spectral-measure representation of K:

  g_i(x) = exp(-pi h b|x|^2) p_i(b|x|^2),  p_i(s) = prod_{a} (2 sin(pi(s-a)/12))^2 [C + sum c_n/(s-n)^2 + d_n/(s-n)]
  u = g1 + FT[g2],  FT[u] = g2 + FT[g1]        (FT by direct numerical Hankel transform)
  h(r) = V_L(r) + u(r / lambda),   V_L(r) = int_0^beta w(t) e^{-t r^2} dt,   w(t) = t^5/120 - t^2  (Lennard-Jones)

Checks: contacts h = V, h' = V' on lattice shells; h^ = 0 on dual shells; h <= V and h^ >= 0 on grids;
h(0) = -2 e_tri with e_tri from direct lattice summation; Poisson summation and energies on other lattices.
Exit status 0 iff everything passes.  Double precision (tolerances stated below).

Usage: python check_pair.py ../certificates/lennard_jones.json"""
import json, sys
from fractions import Fraction
import numpy as np
from scipy.special import j0, j1, gamma

cert = json.load(open(sys.argv[1]))
mm_, nn_ = float(cert["m"]), float(cert["n"])            # Mie exponents, real; Lennard-Jones = (12,6)
Am, Bm = nn_ / (mm_ - nn_), mm_ / (mm_ - nn_)            # V = Am r^-m - Bm r^-n, minimum -1 at r = 1
Pm, Qm = mm_ / 2, nn_ / 2
hd = float(Fraction(cert["h"]))
M = cert["M"]
bad = []


def check(ok, msg):
    print(("ok   " if ok else "FAIL ") + msg, flush=True)
    if not ok:
        bad.append(msg)


# ---------------- lattice data by direct summation (unit spacing)
R = 600
jj, kk = np.meshgrid(np.arange(-700, 701), np.arange(-700, 701))
q = (jj * jj + jj * kk + kk * kk).ravel().astype(float)
q = q[(q > 0) & (q <= R * R)]
dens = 2 / np.sqrt(3)
Sn = np.sum(np.sort(q) ** -Qm) + dens * 2 * np.pi * R ** (2 - nn_) / (nn_ - 2)
Sm = np.sum(np.sort(q) ** -Pm) + dens * 2 * np.pi * R ** (2 - mm_) / (mm_ - 2)
a = (Sm / Sn) ** (1 / (mm_ - nn_))
e_tri = 0.5 * (Am * Sm * a ** -mm_ - Bm * Sn * a ** -nn_)
print(f"direct summation: a = {a:.12f}  e_tri = {e_tri:.12f}")

b = np.sqrt(3) / 2
lam = a * np.sqrt(b)                    # physical = lam * normalised
beta = (2 * np.pi / np.sqrt(3)) / a ** 2 if cert["split"] == "selfdual" else float(Fraction(cert["split"])) / a ** 2
k1 = 4 * np.pi / (np.sqrt(3) * a)


# ---------------- V, V_L, V_S
def V(r):
    return Am * r ** -mm_ - Bm * r ** -nn_


def dV(r):
    return -mm_ * Am * r ** (-mm_ - 1) + nn_ * Bm * r ** (-nn_ - 1)


tg, tw = np.polynomial.legendre.leggauss(300)
ug = (tg + 1) / 2                                         # t = beta u^2 (smooths non-integer powers at 0)
tg = beta * ug ** 2
tw = beta * ug * tw
wt = Am * tg ** (Pm - 1) / gamma(Pm) - Bm * tg ** (Qm - 1) / gamma(Qm)


def VL(r):
    r = np.atleast_1d(r)
    return np.exp(-np.outer(r * r, tg)) @ (tw * wt)


def dVL(r):
    r = np.atleast_1d(r)
    return -2 * r * (np.exp(-np.outer(r * r, tg)) @ (tw * wt * tg))


def VLh(k):
    k = np.atleast_1d(k)
    return np.exp(-np.outer(k * k, 1 / (4 * tg))) @ (tw * wt * np.pi / tg)


# ---------------- cardinal functions, plain product formula
nodes = cert["nodes"]
ext = [float(Fraction(x)) for x in cert["extras"]]
coef = []
for i, name in enumerate(("list1", "list2")):
    c = np.array([ext[3 * i]] + [float.fromhex(x) for x in cert[name]["c"]])
    d = np.array([ext[3 * i + 1]] + [float.fromhex(x) for x in cert[name]["d"]])
    coef.append((c, d, ext[3 * i + 2]))
n0 = np.array([0] + nodes, float)
RES = (0, 1, 3, 4, 7, 9)


def p_eval(i, t):
    c, d, C = coef[i]
    t = np.asarray(t, float)
    fac = np.array([2 * np.sin(np.pi * (t - r) / 12) for r in RES])       # 6 x len
    full = np.prod(fac ** 2, axis=0)
    out = C * full
    for idx, n in enumerate(n0):
        u = t - n
        k = RES.index(int(n) % 12)
        others = np.prod(np.delete(fac, k, axis=0) ** 2, axis=0)
        ratio = np.pi / 6 * np.sinc(u / 12)                                # 2 sin(pi u/12)/u
        out = out + others * ratio * (c[idx] * ratio + d[idx] * ratio * u)
    return out


# radial quadrature in w = sqrt(t):  FT g (s) = (pi/b) int_0^inf e^{-pi h t} p(t) J0(2 pi sqrt(s t)/b) dt
x, w = np.polynomial.legendre.leggauss(1600)
W = 6.6
wq = W * (x + 1) / 2
ww = W * w / 2
tq = wq ** 2
G = [np.exp(-np.pi * hd * tq) * p_eval(i, tq) * 2 * wq * ww for i in (0, 1)]
kap = np.pi / b


def FTg(i, s):
    s = np.atleast_1d(s)
    return kap * (j0(2 * kap * np.outer(np.sqrt(s), wq)) @ G[i])


def dFTg(i, s):                         # d/ds
    s = np.atleast_1d(s)
    z = 2 * kap * np.outer(np.sqrt(s), wq)
    return kap * ((-j1(z) * (kap * wq / np.sqrt(s)[:, None])) @ G[i])


def g(i, s):
    return np.exp(-np.pi * hd * s) * p_eval(i, s)


def u_of(s):                            # u at normalised s
    return g(0, s) + FTg(1, s)


def uh_of(y):
    return g(1, y) + FTg(0, y)


def h_of(r):
    r = np.atleast_1d(np.asarray(r, float))
    return VL(r) + u_of(r * r / a ** 2)


def hh_of(k):
    k = np.atleast_1d(np.asarray(k, float))
    return VLh(k) + lam ** 2 * uh_of(k * k / k1 ** 2)


# ---------------- shells
loesch = sorted({j * j + j * k + k * k for j in range(0, 12) for k in range(0, 12)} - {0})
shells = [n for n in loesch if n <= 27]
sh = np.array(shells, float)
r = a * np.sqrt(sh)
val = h_of(r) - V(r)
e = 1e-4
der = (g(0, sh + e) - g(0, sh - e)) / (2 * e) + dFTg(1, sh)          # du/ds
der = dVL(r) + der * 2 * r / a ** 2 - dV(r)
check(np.max(np.abs(val)) < 1e-9, f"h = V on shells n<=27: max |h-V| = {np.max(np.abs(val)):.2e}")
check(np.max(np.abs(der)) < 1e-6, f"h' = V' on shells n<=27: max = {np.max(np.abs(der)):.2e}")
kk_ = k1 * np.sqrt(sh)
val = hh_of(kk_)
check(np.max(np.abs(val)) < 1e-9, f"h^ = 0 on dual shells: max |h^| = {np.max(np.abs(val)):.2e}")

h0 = h_of(np.array([0.0]))[0]
hh0 = hh_of(np.array([0.0]))[0]
check(abs(h0 + 2 * e_tri) < 1e-7, f"h(0) = {h0:.12f},  -2 e_tri = {-2*e_tri:.12f}, diff {h0+2*e_tri:.2e}")
check(abs(hh0) < 1e-9, f"h^(0) = {hh0:.2e}")

# ---------------- sign conditions on grids (damped scale: multiply by e^{pi h s})
s = np.concatenate([np.linspace(0.3, 4, 3701), np.linspace(4, 12, 3201)])
r = a * np.sqrt(s)
F1 = np.exp(np.pi * hd * s) * (V(r) - h_of(r))
node_ext = np.array([0] + nodes, float)
dist = np.min(np.abs(s[:, None] - node_ext[1:][None, :]), axis=1)
qf = F1 / np.maximum(dist, 0.03) ** 2
# rounding floor: absolute error ~1e-13 in h, amplified by e^{pi h s}; exact value is 0 at the nodes
floor = 1e-8 + 1e-12 * np.exp(np.pi * hd * s)
check(np.all(F1 > -floor) and qf[dist > 0.03].min() > (0.02 if (mm_, nn_) == (12, 6) else 0.002),
      f"h <= V on r/a in [sqrt 0.3, sqrt 12]: min e^(pi h s)(V-h) = {F1.min():.2e}, min quotient {qf[dist>0.03].min():.3f}")
rsmall = np.linspace(0.05, a * np.sqrt(0.3), 300)
check(np.all(V(rsmall) - h_of(rsmall) > 0), "h < V for 0.05 <= r <= a sqrt(0.3)")
y = np.concatenate([np.linspace(1e-3, 4, 4000), np.linspace(4, 12, 3201)])
k = k1 * np.sqrt(y)
F2 = np.exp(np.pi * hd * y) * hh_of(k)
dist = np.min(np.abs(y[:, None] - node_ext[1:][None, :]), axis=1)
qf = F2 / np.maximum(dist, 0.03) ** 2
floor = 1e-8 + 1e-12 * np.exp(np.pi * hd * y)
check(np.all(F2 > -floor) and qf[(dist > 0.03) & (y > 0.3)].min() > (0.02 if (mm_, nn_) == (12, 6) else 0.002) and np.all(F2[y < 0.3] > 0),
      f"h^ >= 0 on |k|/k1 in [0.03, sqrt 12]: min e^(pi h y) h^ = {F2.min():.2e}, min quotient {qf[(dist>0.03)&(y>0.3)].min():.3f}")


# ---------------- Poisson summation and energies on other lattices
def lattice_points(B, rmax):
    n = int(rmax / np.linalg.svd(B, compute_uv=False).min()) + 2
    i, j = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1))
    pts = np.outer(i.ravel(), B[0]) + np.outer(j.ravel(), B[1])
    d = np.sqrt((pts ** 2).sum(1))
    return np.sort(d[(d > 1e-9) & (d <= rmax)])


def Vsum(B):
    R = 250.0
    d = lattice_points(B, R)
    A = abs(np.linalg.det(B))
    return (np.sum(V(d[::-1])) + 2 * np.pi / A * (Am * R ** (2 - mm_) / (mm_ - 2) - Bm * R ** (2 - nn_) / (nn_ - 2)))


rng = np.random.default_rng(1)
lattices = {"triangular a": a * np.array([[1, 0], [0.5, b]]),
            "square 1.0": np.array([[1.0, 0], [0, 1.0]]),
            "oblique": np.array([[1.05, 0], [0.31, 0.97]]),
            "rect": np.array([[0.98, 0], [0, 1.21]]),
            "random": np.eye(2) * 1.03 + 0.15 * rng.standard_normal((2, 2))}
SC = 24.0                              # beyond s = 24 the omitted terms are of size e^{-30}
for name, B in lattices.items():
    A = abs(np.linalg.det(B))
    d = lattice_points(B, a * np.sqrt(SC))
    du, inv = np.unique(np.round(d, 12), return_inverse=True)
    corr = (V(du) - h_of(du))[inv]                     # V - h
    lhs = h0 + Vsum(B) - np.sum(corr)
    Bd = 2 * np.pi * np.linalg.inv(B).T
    w_ = lattice_points(Bd, k1 * np.sqrt(SC))
    wu, inv = np.unique(np.round(w_, 12), return_inverse=True)
    rhs = (hh0 + np.sum(hh_of(wu)[inv])) / A
    E = 0.5 * Vsum(B)
    check(abs(lhs - rhs) < (1e-8 if nn_ >= 5.9 else 1e-6), f"Poisson on {name}: lhs {lhs:.11f} rhs {rhs:.11f} diff {lhs-rhs:.2e}")
    check(E >= e_tri - (1e-9 if nn_ >= 5.9 else 1e-6), f"energy of {name}: {E:.8f} >= e_tri - truncation error")

print("INDEPENDENT CHECK " + ("PASSED" if not bad else f"FAILED ({len(bad)})"))
sys.exit(1 if bad else 0)
