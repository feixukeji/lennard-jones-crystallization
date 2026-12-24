#!/usr/bin/env python
"""Untrusted generator for the q -> infinity limit problem: data only at the first shell,
H1(1) = -e^{pi theta}/6, H1'(1) = -pi theta e^{pi theta}/6, zero elsewhere; extra coordinates D.

Usage: python make_large_exponent_certificate.py OUT.json [D as six comma separated rationals]
"""
import json, os, sys
from fractions import Fraction
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import cardinal_system as card

D = ["0", "135831/10000", "-1", "0", "-12115/1000", "1"]


def main(out, extras=D, M=168, Nq=150, q0=24):
    S = card.System(M=M)
    nn = S.sp.nn
    N = len(nn)
    t1v, t1d = np.zeros((N, 1)), np.zeros((N, 1))
    t1v[0, 0] = -np.exp(np.pi * 0.4) / 6
    t1d[0, 0] = -np.pi * 0.4 * np.exp(np.pi * 0.4) / 6
    ext = np.array([float(Fraction(x)) for x in extras])[:, None]
    a1, a2 = S.solve(t1v, t1d, np.zeros((N, 1)), np.zeros((N, 1)), ext)
    K0 = S.sp.K0
    cert = dict(q0=q0, h="2/5", split="selfdual", M=M, Nq=Nq, extras=[str(Fraction(x)) for x in extras], nodes=nn)
    for name, v in (("list1", a1[:, 0]), ("list2", a2[:, 0])):
        cert[name] = dict(c=[float(v[1 + i]).hex() for i in range(S.N)], d=[float(v[K0 + 1 + i]).hex() for i in range(S.N)])
    json.dump(cert, open(out, "w"), indent=0)
    print("wrote", out, "l1", float(np.abs(a1).sum()), float(np.abs(a2).sum()))


if __name__ == "__main__":
    main(sys.argv[1], extras=sys.argv[2].split(",") if len(sys.argv) > 2 else D)
