"""Untrusted generator of the reference coefficients for the one-parameter family of profiles
e^{-t(s-1)}(A + B(s-1)) (general exponents).
Usage: python generate_tau.py OUTPUT_DIRECTORY

refT.txt : for each of the 15 fundamental solutions "c1 d1 c2 d2" (139 entries each, index 0 unused),
reference coefficients at scale 2^80.  The fundamental solutions are, in this order,
  c0 = 1, d0 = 1, C = 1 in the first list (node data zero), and for n = 1, 3, 4, 7, 9, 12
  value 1 at n (first list), slope 1 at n (first list).
Everything is re-verified inside Lean.
"""
import os
import sys
from fractions import Fraction

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..",
                                "verification", "generators"))
import cardinal_system as card  # noqa: E402

OUT = sys.argv[1]
NODES = [1, 3, 4, 7, 9, 12]
S = card.System(M=276, h=0.4, tau0=card.kappa, Nq=300)
K0, N = S.sp.K0, S.N
assert N == 138 and K0 == 139
nb = 3 + 2 * len(NODES)
ext, v, d, z = np.zeros((6, nb)), np.zeros((N, nb)), np.zeros((N, nb)), np.zeros((N, nb))
for j in range(3):
    ext[j, j] = 1
for i, n in enumerate(NODES):
    k = S.sp.nn.index(n)
    v[k, 3 + 2 * i] = 1
    d[k, 4 + 2 * i] = 1
a1, a2 = S.solve(v, d, z, z, ext)


def toint(x):
    return round(Fraction(float(x)) * 2 ** 80)


out = []
for b in range(nb):
    for a in (a1, a2):
        out += [0] + [toint(a[i, b]) for i in range(1, K0)]
        out += [0] + [toint(a[K0 + i, b]) for i in range(1, K0)]
with open(os.path.join(OUT, "refT.txt"), "w", newline="") as f:
    f.write(" ".join(map(str, out)))
print(len(out), "integers")
