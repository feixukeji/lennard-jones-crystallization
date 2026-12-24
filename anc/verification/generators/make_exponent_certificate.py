#!/usr/bin/env python
"""Untrusted generator of the certificates for verify_exponents.py on the q-interval [a, a+1].

Usage: python make_exponent_certificate.py A OUT.json ['[["d0",...],...]']

A linear program chooses the extra coordinates d(q) (a polynomial in q on the interval); the Chebyshev
coefficient systems are then solved in double precision.  For A >= 13 the extra coordinates are the cubic
interpolant of D/q^2 (D: the choice of the large-exponent limit).  For A = 12 a larger finite block is used.
The optional third argument prescribes d(q) (used by the negative tests)."""
import json, os, sys, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cardinal_system as card
from cardinal_system import kappa
import lp_search as lp

DBIG = [0, 13.5831, -1, 0, -12.115, 1]


def choose(qlo, qhi):
    qc, w = (qlo + qhi) / 2, (qhi - qlo) / 2
    qs = np.concatenate([[qlo], qc + w * np.cos(np.pi * (np.arange(5) + 0.5) / 5), [qhi]])
    data = [lp.rows_for([q]) for q in qs]
    for deg in (2, 3):
        for R, C0 in ((30, 0.01), (30, 0.005), (60, 0.003)):
            th, d = lp.solve_poly(qs, data, qc, w, deg, R=R, C0=C0)
            if th is None or d <= 0:
                continue
            # prefer small extras with at least 70% of the optimal margin
            th2 = small(qs, data, qc, w, deg, 0.7 * d, R, C0)
            return deg, (th2 if th2 is not None else th), d
    raise RuntimeError("no extras found")


def small(qs, data, qc, w, deg, d0, R, C0):
    nt = 6
    A, b = [], []
    for q, (Aq, bq) in zip(qs, data):
        xi = (q - qc) / w
        A.append(np.hstack([Aq[:, :nt] * xi ** k for k in range(deg + 1)]))
        b.append(bq - d0 * Aq[:, nt])
    A, b = np.vstack(A), np.concatenate(b)
    n = nt * (deg + 1)
    ex, eb = [], []
    for q in qs:
        xi = (q - qc) / w
        for col, sg in ((2, 1), (5, -1)):
            r = np.zeros(n)
            r[[col + nt * k for k in range(deg + 1)]] = [sg * xi ** k for k in range(deg + 1)]
            ex.append(r)
            eb.append(-C0)
    A, b = np.vstack([A] + ex), np.concatenate([b, eb])
    res = linprog(np.ones(2 * n), A_ub=np.hstack([A, -A]), b_ub=b, bounds=[(0, R)] * (2 * n), method="highs")
    if res.status:
        return None
    return (res.x[:n] - res.x[n:]).reshape(deg + 1, nt)


def extras(a):
    lo, hi = a, a + 1
    if a == 1:
        deg, th, margin = choose(1.001, 2.0)
    elif a <= 12:
        deg, th, margin = choose(float(lo), float(hi))
    else:
        qc, w = (lo + hi) / 2, (hi - lo) / 2
        xi = np.cos(np.pi * (np.arange(4) + 0.5) / 4)
        V = np.vander(xi, 4, increasing=True)
        coef = np.linalg.solve(V, np.array([np.array(DBIG, float) / (qc + w * x) ** 2 for x in xi]))
        return [[str(Fraction(float(v)).limit_denominator(10 ** 12)) for v in row] for row in coef]
    print("LP margin", margin, "degree", deg, flush=True)
    return [[str(Fraction(int(round(v * 100000)), 100000)) for v in row] for row in th]


def make(a, out, d, J=28, M=168, Nq=150):
    qlo, qhi = a, a + 1
    qc, w = (qlo + qhi) / 2, (qhi - qlo) / 2
    t0 = time.time()
    dfr = [[Fraction(x) for x in row] for row in d]
    deg = len(dfr) - 1
    delta = [[float(x) for x in row] for row in dfr] + [[0.0] * 6] * (3 - deg)
    ext = np.zeros((6, J))
    for r in range(6):
        d0, d1, d2, d3 = [delta[p][r] for p in range(4)]
        ext[r, 0] = w * (d0 + d2 / 4)
        ext[r, 1] = w * (d1 / 4 + d3 / 8)
        ext[r, 2] = w * d2 / 12
        ext[r, 3] = w * d3 / 32
    S = card.System(M=M, Nq=240)
    m = np.array(S.sp.nn, float)
    xi = np.cos(np.pi * (np.arange(J + 1) + 0.5) / (J + 1))
    vals = [[], [], [], []]
    for x in xi:
        lp._cache.clear()
        q = qc + w * x
        T1, T2 = lp.pure(q)
        k = lp.kap_q(q)
        v1, d1 = T1(m, kappa, 0.4)
        v2, d2 = T2(m, kappa, 0.4)
        for lst, v in zip(vals, (v1 / k, d1 / k, v2 / k, d2 / k)):
            lst.append(v)
    dct = np.array([[2 * np.cos(np.pi * k * (i + 0.5) / (J + 1)) / (J + 1) for i in range(J + 1)]
                    for k in range(1, J + 1)])
    t1v, t1d, t2v, t2d = [np.array(v).T @ dct.T for v in vals]
    a1, a2 = S.solve(t1v, t1d, t2v, t2d, ext)
    K0 = S.sp.K0
    cert = dict(qlo=str(qlo), qhi=str(qhi), J=J, M=M, Nq=Nq, K=24, nodes=S.sp.nn,
                d=[[str(x) for x in row] for row in dfr])
    for name, v in (("list1", a1), ("list2", a2)):
        cert[name] = [dict(c=[float(v[1 + i, k]).hex() for i in range(S.N)],
                           d=[float(v[K0 + 1 + i, k]).hex() for i in range(S.N)]) for k in range(J)]
    if a == 12:
        # zero the double-precision noise (< 1e-15) in the far coefficients; otherwise the factor e^{pi n/6}
        # in the quadrature error balls dominates (any reference list is allowed)
        for name in ("list1", "list2"):
            for L in cert[name]:
                for key in ("c", "d"):
                    L[key] = [(0.0 if abs(float.fromhex(x)) < 1e-15 else float.fromhex(x)).hex() for x in L[key]]
    with open(out, "w") as fh:
        json.dump(cert, fh)
    print("wrote", out, f"{time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    a, out = int(sys.argv[1]), sys.argv[2]
    d = json.loads(sys.argv[3]) if len(sys.argv) > 3 else extras(a)
    make(a, out, d, M=216 if a == 12 else 168)
