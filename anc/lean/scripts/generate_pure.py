"""Untrusted generator of the reference coefficients for the pure power r^-12 (Proposition 4.3).
Usage: python generate_pure.py OUTPUT_DIRECTORY

refP.txt : "c1 d1 c2 d2" (139 entries each, index 0 unused), reference coefficients at scale 2^80.

The quadrature nodes and the approximate inverses (quad.txt, inv.txt) do not depend on the
potential and are those of generate_data.py.  Everything is re-verified inside Lean.
"""
import os
import sys
from fractions import Fraction

import numpy as np
from scipy.special import expn, gammaincc

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..",
                                "verification", "generators"))
import cardinal_system as card  # noqa: E402

OUT = sys.argv[1]
M = 276
kappa = card.kappa
H = 0.4
# (c10, d10, C1, c20, d20, C2), Section 4.5 of the paper
EXT = [Fraction(s) for s in "0,71/10,-1/2,41/5,0,1/2".split(",")]


def T1(s):
    v = s ** -6.0 * gammaincc(6, kappa * s)
    dv = -6 * s ** -7.0 * gammaincc(7, kappa * s)
    e = np.exp(np.pi * H * s)
    return e * v, e * (dv + np.pi * H * v)


def T2(y):
    c = kappa ** 5 / 120
    v = kappa * c * expn(6, kappa * y)
    dv = -kappa ** 2 * c * expn(5, kappa * y)
    e = np.exp(np.pi * H * y)
    return -e * v, -e * (dv + np.pi * H * v)


S = card.System(M=M, h=H, tau0=kappa, Nq=300)
K0 = S.sp.K0
assert S.N == 138 and K0 == 139
m = np.array(S.sp.nn, float)
v1, d1 = T1(m)
v2, d2 = T2(m)
e = np.array([float(v) for v in EXT])[:, None]
a1, a2 = (a[:, 0] for a in S.solve(v1[:, None], d1[:, None], v2[:, None], d2[:, None], e))


def toint(x, sh):
    return round(Fraction(float(x)) * 2 ** sh)


ref = []
for v in (a1, a2):
    ref += [toint(v[i], 80) for i in range(K0)] + [toint(v[K0 + i], 80) for i in range(K0)]
with open(os.path.join(OUT, "refP.txt"), "w", newline="") as f:
    f.write(" ".join(map(str, ref)))
print("l1 norms", [float(np.abs(a[1:K0]).sum() + np.abs(a[K0 + 1:2 * K0]).sum()) for a in (a1, a2)])

# ------------------------------------------------ floating point sanity check of the signs
sp = S.sp
for name, lo in (("F1", 0.125), ("F2", 0.0)):
    s = np.arange(lo + 0.005, 89.5, 0.01)
    dist = np.min(np.abs(s[:, None] - m[None, :]), axis=1)
    if name == "F1":
        F = T1(s)[0] - (sp.pmat(s) @ a1 + sp.Kmat(s) @ a2)
    else:
        F = (sp.pmat(s) @ a2 + sp.Kmat(s) @ a1) - T2(s)[0]
    far = dist > 1 / 8
    q = F[~far] / np.maximum(dist[~far], 1e-9) ** 2
    print(name, "min off nodes %.3e at %.3f" % (F[far].min(), s[far][F[far].argmin()]),
          "| min F/dist^2 near nodes %.3e" % q[dist[~far] > 1e-3].min())
