#!/usr/bin/env python
"""Independent mechanical checks of two combinatorial arguments of the paper (tests, not proofs).
 A. Fourier rigidity lemma: brute force over reduced forms  alpha x^2 + beta xy + gamma y^2: the only ones with
    6 gamma/D, 6 alpha/D, 3 beta/D integers (D = 4 alpha gamma - beta^2) are (1, +-1, 1).
 B. volume lemma: execute the elimination scheme on random defected configurations with and without a frozen
    boundary; check that every mobile point gets placed, that each two-bond placement uses a triangle with all
    squared sides in 1 +- 1/50, and that  n_free + roots <= 7|B|,  one-bond placements <= 6|B|.

Usage: python check_combinatorics.py            (the option --no-type1 removes a case of the scheme and must fail)
"""
import itertools, sys
import numpy as np
from scipy.spatial import cKDTree

bad = []


def check(ok, msg):
    print(("ok   " if ok else "FAIL ") + msg, flush=True)
    if not ok:
        bad.append(msg)


# ---------------- A
found = []
for al in range(1, 201):
    for ga in range(al, 401):
        for be in range(-al, al + 1):
            D = 4 * al * ga - be * be
            if 6 * ga % D == 0 and 6 * al % D == 0 and 3 * be % D == 0:
                found.append((al, be, ga))
check(sorted(found) == [(1, -1, 1), (1, 1, 1)], f"reduced forms with integral 3/2 M^-1: {found}")

# ---------------- B
TAU = 1 / 50
rng = np.random.default_rng(5)
TYPE1 = os_type1 = None
SKIP_TYPE1 = len(sys.argv) > 1 and sys.argv[1] == "--no-type1"          # reverse test: must FAIL


def lattice(R):
    n = int(2 * R) + 4
    i, j = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1))
    p = np.stack([i.ravel() + 0.5 * j.ravel(), np.sqrt(3) / 2 * j.ravel()], 1)
    return p[np.hypot(p[:, 0], p[:, 1]) <= R]


def run(X, Fz):
    """X mobile (nX x 2), Fz frozen. returns (nB, n_free_incl_roots, n_one, n_two, type1, type2, ok)"""
    Y = np.vstack([X, Fz]) if len(Fz) else X
    nX = len(X)
    tree = cKDTree(Y)
    wheels = {}
    hexa = np.zeros(len(Y), bool)
    for i in range(nX):
        nb = [j for j in tree.query_ball_point(Y[i], 1.3) if j != i]
        if len(nb) != 6:
            continue
        p = Y[nb] - Y[i]
        o = np.argsort(np.arctan2(p[:, 1], p[:, 0]))
        nb, p = [nb[k] for k in o], p[o]
        s1 = (p ** 2).sum(1)
        s2 = ((np.roll(p, -1, 0) - p) ** 2).sum(1)
        if np.all(np.abs(s1 - 1) <= TAU) and np.all(np.abs(s2 - 1) <= TAU):
            hexa[i] = True
            mob = [k for k in range(6) if nb[k] < nX]
            st = min(mob, key=lambda k: nb[k]) if mob else int(np.argmin(nb))
            wheels[i] = nb[st:] + nb[:st]
    B = int((~hexa[:nX]).sum())
    placed = np.zeros(len(Y), bool)
    placed[nX:] = True
    cnt = dict(free=0, one=0, two=0, t1=0, t2=0)
    okgeo = [True]

    def two(v, p, q):
        sides = [((Y[v] - Y[p]) ** 2).sum(), ((Y[v] - Y[q]) ** 2).sum(), ((Y[p] - Y[q]) ** 2).sum()]
        if not (placed[p] and placed[q] and all(abs(s - 1) <= TAU + 1e-12 for s in sides)):
            okgeo[0] = False
        placed[v] = True
        cnt["two"] += 1

    def go_round(i, start):
        w = wheels[i]
        k0 = w.index(start)
        for d in range(1, 6):
            v, prev = w[(k0 + d) % 6], w[(k0 + d - 1) % 6]
            if not placed[v]:
                two(v, i, prev)

    seen = set()
    for r in sorted(wheels):
        if r in seen:
            continue
        K, stack = [r], [r]
        seen.add(r)
        while stack:
            i = stack.pop()
            for j in wheels[i]:
                if j in wheels and j not in seen:
                    seen.add(j)
                    K.append(j)
                    stack.append(j)
        K.sort()
        t1 = None
        for i in K:
            for k in range(6):
                if wheels[i][k] >= nX and wheels[i][(k + 1) % 6] >= nX:
                    t1 = (i, wheels[i][k], wheels[i][(k + 1) % 6])
                    break
            if t1:
                break
        if t1 and not SKIP_TYPE1:
            cnt["t1"] += 1
            i, f, f2 = t1
            if placed[i]:
                okgeo[0] = False
            two(i, f, f2)
            go_round(i, f)
        else:
            cnt["t2"] += 1
            if not any(j < nX and not hexa[j] for i2 in K for j in wheels[i2]):
                okgeo[0] = False                          # claim: a type (ii) component has a mobile bad neighbour
            i = K[0]
            if placed[i]:
                okgeo[0] = False
            placed[i] = True
            cnt["free"] += 1
            pl = [j for j in wheels[i] if placed[j]]
            if not pl:
                placed[wheels[i][0]] = True
                cnt["one"] += 1
                pl = [wheels[i][0]]
            go_round(i, pl[0])
        # breadth first over K
        done, queue = {i}, [i]
        while queue:
            i2 = queue.pop(0)
            for j in wheels[i2]:
                if j in wheels and j not in done:
                    done.add(j)
                    queue.append(j)
                    go_round(j, i2)
    cnt["free"] += int((~placed[:nX]).sum())
    total = cnt["free"] + cnt["one"] + cnt["two"]
    return B, cnt, okgeo[0] and total == nX


allok, maxr0, maxr1, types = True, 0.0, 0.0, [0, 0]
for trial in range(600):
    R = rng.uniform(2.5, 7.0)
    frozen = trial % 3 != 0
    if frozen:
        far = lattice(R + 4)
        r = np.hypot(far[:, 0], far[:, 1])
        S, Fz = far[r <= R], far[r > R]
        if trial % 6 == 1:                               # frozen holes inside the mobile region
            h = rng.choice(len(S), max(1, len(S) // 12), replace=False)
            Fz = np.vstack([Fz, S[h]])
            S = np.delete(S, h, 0)
    else:
        S, Fz = lattice(R), np.zeros((0, 2))
    X = S + rng.uniform(0, 0.004) * rng.standard_normal(S.shape)
    ndef = rng.integers(0, 6) if trial % 2 else 0
    for _ in range(ndef):                                # move particles somewhere else (vacancy + interstitial)
        X[rng.integers(len(X))] = rng.uniform(-R, R, 2)
    B, cnt, ok = run(X, Fz)
    allok &= ok and cnt["free"] <= 7 * B and cnt["one"] <= 6 * B
    types[0] += cnt["t1"]
    types[1] += cnt["t2"]
    if B:
        maxr0, maxr1 = max(maxr0, cnt["free"] / B), max(maxr1, cnt["one"] / B)
    else:
        allok &= cnt["free"] == 0 and cnt["one"] == 0
check(allok, f"600 configurations: all placed, triangle condition, counts; max n_free/|B| = {maxr0:.2f} (<= 7), "
             f"max n_one/|B| = {maxr1:.2f} (<= 6); components of type (i): {types[0]}, type (ii): {types[1]}")
print("COMBINATORIAL CHECK " + ("PASSED" if not bad else f"FAILED ({len(bad)})"))
sys.exit(1 if bad else 0)
