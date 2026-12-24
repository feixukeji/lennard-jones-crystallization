"""Untrusted generator of the data files read by the Lean checkers (directory ../data).
Usage: python generate_data.py OUTPUT_DIRECTORY

quad.txt : "nq X_1..X_nq W_1..W_nq", Gauss-Legendre nodes and weights on [-1,1] at scale 2^420
ref.txt  : "c1 d1 c2 d2" (139 entries each, index 0 unused), reference coefficients at scale 2^80
inv.txt  : R+ then R- (276 x 276, row major), approximate inverses of I -/+ D at scale 2^30
Everything is re-verified inside Lean.
"""
import os
import sys
from fractions import Fraction
import numpy as np
from flint import arb, fmpq, ctx

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..",
                                "verification", "generators"))
import cardinal_system as card  # noqa: E402

OUT = sys.argv[1]
M = 276
NQ = 180

# ---------------------------------------------------------------- quadrature
ctx.prec = 900
X, W = [], []
for k in range(NQ):
    x, w = arb.legendre_p_root(NQ, k, weight=True)
    for val, out in ((x, X), (w, W)):
        v = (val * arb(2) ** 420 + arb("0.5")).floor().unique_fmpz()
        assert v is not None
        out.append(int(v))
with open(OUT + "/quad.txt", "w") as f:
    f.write(" ".join(map(str, [NQ] + X + W)))
print("quad done", flush=True)

# ---------------------------------------------------------------- reference solution
S = card.System(M=M, h=0.4, tau0=card.kappa, Nq=300)
N = S.N
assert N == 138
ext = [Fraction(s) for s in "19/10,8,-1/2,4,-39/10,1/2".split(",")]
e = np.array([float(v) for v in ext])[:, None]
v1, d1, v2, d2 = S.lj_data()
a1, a2 = S.solve(v1[:, None], d1[:, None], v2[:, None], d2[:, None], e)
K0 = S.sp.K0
assert K0 == 139


def toint(x, sh):
    return round(Fraction(float(x)) * 2 ** sh)


ref = []
for v in (a1[:, 0], a2[:, 0]):
    ref += [toint(v[i], 80) for i in range(K0)] + [toint(v[K0 + i], 80) for i in range(K0)]
with open(OUT + "/ref.txt", "w") as f:
    f.write(" ".join(map(str, ref)))
print("ref done; l1 norms", [float(np.abs(a[1:K0]).sum() + np.abs(a[K0 + 1:2 * K0]).sum()) for a in (a1[:, 0], a2[:, 0])], flush=True)

# ---------------------------------------------------------------- approximate inverses
m = np.array(S.sp.nn, float)
Kv = S.sp.Kmat(m)
dK = S.sp.Kmat(m, 1)
J = np.vstack([Kv / S.Q[:, None], (dK - S.D[:, None] * Kv) / S.Q[:, None]])
D0 = -J[:, S.pos]                                  # ordering (all c, then all d)
perm = [(k % 2) * N + k // 2 for k in range(2 * N)]  # interleaved index k = 2r + l
D = D0[np.ix_(perm, perm)]
Id = np.eye(2 * N)
out = []
for eps in (1, -1):
    R = np.linalg.inv(Id - eps * D)
    print("eps", eps, "||R||_1 =", np.abs(R).sum(axis=0).max(),
          "resid", np.abs(Id - R @ (Id - eps * D)).sum(axis=0).max(), flush=True)
    out += [toint(x, 30) for x in R.ravel()]
with open(OUT + "/inv.txt", "w") as f:
    f.write(" ".join(map(str, out)))
print("max |D| column sum", np.abs(D).sum(axis=0).max())
