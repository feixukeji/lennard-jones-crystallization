#!/usr/bin/env python
"""Untrusted: build extra coordinates and reference lists for a real pair (m,n) from the exponent
certificates:  extras = A kappa_P int_Q^P d(q) dq, with d from certificates/exponents for q < 24 and
d = D/q^2 for q >= 24.  The output is checked by independent/check_mie.py.

Usage: python make_mie_pair.py M N OUT.json
"""
import json, os, sys
from fractions import Fraction
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import cardinal_system as card
import lp_search as me
from cardinal_system import kappa

DBIG = np.array([0, 13.5831, -1, 0, -12.115, 1])
QBIG = 24


CERT = os.path.join(HERE, "..", "certificates", "exponents")


def integral(Q, P):
    out = np.zeros(6)
    lo = int(np.floor(Q))
    while lo < min(P, QBIG):
        c = json.load(open(os.path.join(CERT, f"q_{lo:02d}_{lo+1:02d}.json")))
        x1, x2 = max(Q, lo), min(P, lo + 1)
        if x2 > x1:
            xi1, xi2 = (x1 - lo - 0.5) / 0.5, (x2 - lo - 0.5) / 0.5
            for p, row in enumerate(c["d"]):
                out += 0.5 * (xi2 ** (p + 1) - xi1 ** (p + 1)) / (p + 1) * np.array([float(Fraction(x)) for x in row])
        lo += 1
    if P > QBIG:
        out += DBIG * (1 / max(Q, QBIG) - 1 / P)
    return out


def main(m, n, out, M=168):
    P, Q = m / 2, n / 2
    with mp.workdps(30):
        def Z(s):
            w = mp.mpf(s) / 2
            return 6 * mp.zeta(w) * mp.dirichlet(w, [0, 1, -1])
        a = (Z(m) / Z(n)) ** (mp.mpf(1) / (mp.mpf(m) - mp.mpf(n)))
        Aa = float(mp.mpf(n) / (mp.mpf(m) - mp.mpf(n)) * a ** -mp.mpf(m))
        Ba = float(mp.mpf(m) / (mp.mpf(m) - mp.mpf(n)) * a ** -mp.mpf(n))
    kP = me.kap_q(P)
    assert abs(Ba / Aa - kP / me.kap_q(Q)) < 1e-9 * Ba / Aa
    ext = Aa * kP * integral(Q, P)
    ext = ext * float(os.environ.get("LJ_EXTRA_SCALE", "1"))    # reverse tests only
    TP, TQ = me.pure(P), me.pure(Q)
    S = card.System(M=M)
    mm = np.array(S.sp.nn, float)
    tp1, tp2 = TP[0](mm, kappa, 0.4), TP[1](mm, kappa, 0.4)
    tq1, tq2 = TQ[0](mm, kappa, 0.4), TQ[1](mm, kappa, 0.4)
    v1, d1 = [Aa * x - Ba * y for x, y in zip(tp1, tq1)]
    v2, d2 = [Aa * x - Ba * y for x, y in zip(tp2, tq2)]
    a1, a2 = S.solve(v1[:, None], d1[:, None], v2[:, None], d2[:, None], ext[:, None])
    K0 = S.sp.K0
    cert = dict(m=m, n=n, h="2/5", split="selfdual", M=M, extras=[str(Fraction(float(x))) for x in ext], nodes=S.sp.nn)
    for name, v in (("list1", a1[:, 0]), ("list2", a2[:, 0])):
        cert[name] = dict(c=[float(v[1 + i]).hex() for i in range(S.N)], d=[float(v[K0 + 1 + i]).hex() for i in range(S.N)])
    json.dump(cert, open(out, "w"))
    print(f"pair ({m},{n}): a = {float(a):.8f}  extras {np.round(ext, 5)} -> {out}")


if __name__ == "__main__":
    main(float(sys.argv[1]), float(sys.argv[2]), sys.argv[3])
