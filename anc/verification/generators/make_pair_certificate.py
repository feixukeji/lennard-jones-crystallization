"""Untrusted generator: double-precision solve of the node equations -> certificate for verify_pair.py.
The verifier recomputes every residual rigorously, so no accuracy claim is made here.

Usage: python make_pair_certificate.py --out OUT.json [--extras c0,d0,C,c0',d0',C'] [--M 168] [--Nq 150]
"""
import json, argparse
from fractions import Fraction
import numpy as np
import cardinal_system as card

ap = argparse.ArgumentParser()
ap.add_argument("--extras", default="19/10,8,-1/2,4,-39/10,1/2")
ap.add_argument("--M", type=int, default=168)
ap.add_argument("--Nq", type=int, default=150)
ap.add_argument("--out", required=True)
a = ap.parse_args()

ext = [Fraction(x) for x in a.extras.split(",")]
S = card.System(M=a.M, h=0.4, tau0=card.kappa, Nq=240)
v1, d1, v2, d2 = S.lj_data()
e = np.array([float(x) for x in ext])[:, None]
a1, a2 = S.solve(v1[:, None], d1[:, None], v2[:, None], d2[:, None], e)
K0 = S.sp.K0
out = dict(m=12, n=6, h="2/5", split="selfdual", M=a.M, Nq=a.Nq, extras=[str(x) for x in ext], nodes=S.sp.nn)
for name, v in (("list1", a1[:, 0]), ("list2", a2[:, 0])):
    out[name] = dict(c=[float(v[1 + i]).hex() for i in range(S.N)], d=[float(v[K0 + 1 + i]).hex() for i in range(S.N)])
json.dump(out, open(a.out, "w"), indent=0)
print("wrote", a.out, "nodes", S.N, "l1", [float(np.abs(x).sum()) for x in (a1, a2)])
