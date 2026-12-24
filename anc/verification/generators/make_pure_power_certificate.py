#!/usr/bin/env python
"""Untrusted generator: certificate for the sharp auxiliary function of the pure inverse power s^-q
(s = r^2/a^2, unit normalisation).

Usage: python make_pure_power_certificate.py Q OUT.json [six extra coordinates, comma separated]
"""
import json, os, sys
from fractions import Fraction
import numpy as np
from scipy.special import gammaincc, gamma, expn
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import cardinal_system as card
import lp_search as lp
from cardinal_system import kappa
from lp_search import Family, Grid


def install(q):
    def T1(s, tau0, h):
        x = tau0 * s
        V = s ** -float(q) * gammaincc(q, x)
        dV = -q * s ** (-q - 1.0) * gammaincc(q + 1, x)
        e = np.exp(np.pi * h * s)
        return e * V, e * (dV + np.pi * h * V)

    def T2(y, tau0, h):
        y = np.asarray(y, float)
        z = kappa ** 2 * y / tau0
        c = tau0 ** (q - 1) / gamma(q)
        V = kappa * c * expn(q, z)
        dV = -kappa ** 3 / tau0 * c * expn(q - 1, z)
        e = np.exp(np.pi * h * y)
        return -e * V, -e * (dV + np.pi * h * V)

    card.T1 = lp.T1 = T1
    card.T2 = lp.T2 = T2


def main(q, out, M=168, Nq=150, given=None):
    install(q)
    if given is not None:                       # reverse tests: exact interpolant with prescribed extras
        solve_and_write(q, out, M, Nq, [Fraction(x) for x in given.split(",")], None)
        return
    S = card.System(M=132)
    G = Grid(Family(S))
    th, d = G.solve([(-60, 60)] * 6)
    print("LP margin", d, flush=True)
    assert d is not None and d > 0
    A = np.hstack([G.A[:, :-1], -G.A[:, :-1]])
    b_ = G.b - 0.6 * min(d, 1.0) * G.A[:, -1]
    ext = None
    for C0 in (0.5, 0.25, 0.1, 0.03):
        ex = np.zeros((2, 12)); ex[0, 2] = 1; ex[0, 8] = -1; ex[1, 5] = -1; ex[1, 11] = 1
        res = linprog(np.ones(12), A_ub=np.vstack([A, ex]), b_ub=np.concatenate([b_, [-C0, -C0]]), bounds=[(0, 200)] * 12, method="highs")
        if res.status:
            continue
        x = res.x[:6] - res.x[6:]
        for den in (10, 100, 1000, 10000):
            e_ = [Fraction(int(round(v * den)), den) for v in x]
            if G.margin(np.array([float(v) for v in e_])) > 0.4 * min(d, 1.0):
                ext = e_
                break
        if ext:
            break
    assert ext is not None
    solve_and_write(q, out, M, Nq, ext, d)


def solve_and_write(q, out, M, Nq, ext, d):
    S = card.System(M=M)
    v1, d1, v2, d2 = S.lj_data()
    e = np.array([float(x) for x in ext])[:, None]
    a1, a2 = S.solve(v1[:, None], d1[:, None], v2[:, None], d2[:, None], e)
    K0 = S.sp.K0
    cert = dict(q=q, h="2/5", split="selfdual", M=M, Nq=Nq, extras=[str(x) for x in ext], nodes=S.sp.nn, lp_margin=d)
    for name, v in (("list1", a1[:, 0]), ("list2", a2[:, 0])):
        cert[name] = dict(c=[float(v[1 + i]).hex() for i in range(S.N)], d=[float(v[K0 + 1 + i]).hex() for i in range(S.N)])
    json.dump(cert, open(out, "w"), indent=0)
    print("wrote", out, "extras", [str(x) for x in ext], flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2], given=sys.argv[3] if len(sys.argv) > 3 else None)
