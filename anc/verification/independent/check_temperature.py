#!/usr/bin/env python
"""Independent numerical checks of the positive temperature arguments.  Shares no code with the verifiers.
h_LJ and h_6 are built from their definitions by check_pair.py and check_pure_power.py (only their
function-definition parts are executed here).

 1. frozen-boundary identity  delta = W + Psi/2  (LJ and compressed crystal, also with |X| != |S|);
 2. h_b = t h_a(x a/b) + a^-12 (t^2-t) h_6(x/b):  h_b <= V, contacts on b A2;
 3. comparison  delta_b(Y) >= delta_a(Y a/b);
 4. geometry of the volume lemma (Jacobian bound, random triangles);
 5. Metropolis at low temperature: E delta / (N T) close to 1 (equipartition), far below the bound of the paper.

Usage: python check_temperature.py
"""
import os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
bad = []


def check(ok, msg):
    print(("ok   " if ok else "FAIL ") + msg, flush=True)
    if not ok:
        bad.append(msg)


def load(path, cert):
    src = open(path).read().split("# ---------------- shells")[0]
    ns = {"__name__": "indep_part", "__file__": path}
    old = sys.argv
    sys.argv = [path, cert]
    exec(compile(src, path, "exec"), ns)
    sys.argv = old
    return ns


CERT = os.path.join(HERE, "..", "certificates")
LJ = load(os.path.join(HERE, "check_pair.py"), os.path.join(CERT, "lennard_jones.json"))
P6 = load(os.path.join(HERE, "check_pure_power.py"), os.path.join(CERT, "pure_power_r12.json"))
SCALE = float(os.environ.get("LJ_H6_SCALE", "1"))       # reverse test: 1.001 must be rejected
a = LJ["a"]
e = LJ["e_tri"]
Z6 = -2 * e * a ** 6
RT = np.random.default_rng(7)


def V(r):
    return r ** -12.0 - 2 * r ** -6.0


# radial tables of h_a and h_6 (cubic interpolation in r)
rg = np.linspace(0, 16.0, 8001)


def table(fun):
    out = np.zeros_like(rg)
    for k in range(0, len(rg), 500):
        out[k:k + 500] = fun(rg[k:k + 500])
    return out


from scipy.interpolate import CubicSpline

SPa = CubicSpline(rg, table(LJ["h_of"]))
SP6 = CubicSpline(rg, table(P6["h_of"]) * SCALE)


def h_a(r):
    r = np.asarray(r, float)
    out = np.where(r < 16, SPa(np.minimum(r, 16)), 0.0)
    far = r >= 16
    if np.any(far):
        out = np.where(far, LJ["VL"](r.ravel()).reshape(r.shape), out)
    return out


def h_6(r):
    r = np.asarray(r, float)
    out = np.where(r < 16, SP6(np.minimum(r, 16)), 0.0)
    far = r >= 16
    if np.any(far):
        out = np.where(far, P6["VL"](r.ravel()).reshape(r.shape), out)
    return out


def h_b(r, t):
    lamb = t ** (1 / 6)                      # a/b
    return t * h_a(r * lamb) + a ** -12 * (t * t - t) * h_6(r * lamb / a)


def lattice(b, R):
    n = int(2 * R / b) + 3
    i, j = np.meshgrid(np.arange(-n, n + 1), np.arange(-n, n + 1))
    p = b * np.stack([i.ravel() + 0.5 * j.ravel(), np.sqrt(3) / 2 * j.ravel()], 1)
    return p[np.hypot(p[:, 0], p[:, 1]) <= R]


def dist(x, y):
    return np.sqrt(((x[:, None, :] - y[None, :, :]) ** 2).sum(-1))


# ---------------- 1, 2, 3
for t in (1.0, 1.15, 1.6):
    b = a * t ** (-1 / 6)
    mu = abs(e) * (7 * t * t - 8 * t)
    r = np.linspace(0.75, 6, 4000)
    w = V(r) - h_b(r, t)
    check(w.min() > -1e-7 * t * t, f"t={t}: h_b <= V on [0.75,6] (min V-h_b = {w.min():.2e})")
    sh = b * np.sqrt(np.array([1, 3, 4, 7, 9, 12, 13, 16], float))
    check(np.max(np.abs(V(sh) - h_b(sh, t))) < 1e-7 * t * t, f"t={t}: h_b = V on shells (max {np.max(np.abs(V(sh)-h_b(sh,t))):.1e})")
    S = lattice(b, 2.05 * b)
    far = lattice(b, 260 * b)
    isS = (np.hypot(far[:, 0], far[:, 1]) <= 2.05 * b)
    xi = far[~isS]
    R = np.hypot(xi[:, 0], xi[:, 1]).max()

    def H(X):
        d = dist(X, X)
        iu = np.triu_indices(len(X), 1)
        tot = V(d[iu]).sum()
        for k in range(0, len(X)):
            tot += V(np.sqrt(((xi - X[k]) ** 2).sum(1))).sum()
        return tot

    HS = H(S)
    for trial, (du, extra) in enumerate(((0.03, 0), (0.08, 0), (0.05, -2), (0.05, 1))):
        X = S + du * b * RT.uniform(-1, 1, S.shape)
        if extra < 0:
            X = X[:extra]
        elif extra > 0:
            X = np.vstack([X, [[0.5 * b, b / np.sqrt(12) * 1.7]]])
        direct = H(X) - HS - mu * (len(X) - len(S))
        Y = np.vstack([X, S])
        c = np.r_[np.ones(len(X)), -np.ones(len(S))]
        Psi = c @ h_b(dist(Y, Y), t) @ c
        near = xi[np.hypot(xi[:, 0], xi[:, 1]) <= 12 * b]
        dm = dist(X, X)[np.triu_indices(len(X), 1)]
        dn = dist(X, near).ravel()
        W = sum((V(d) - h_b(d, t)).sum() for d in (dm, dn))
        err = abs(direct - W - Psi / 2)
        check(err < 2e-5 * max(1, abs(direct) * 0.01) * t * t, f"t={t} trial {trial} |X|-|S|={len(X)-len(S):+d}: delta direct {direct:.7f} = W+Psi/2 {W+Psi/2:.7f} (diff {err:.1e})")
        check(W >= -1e-6 and Psi >= -1e-6, f"   W = {W:.5f} >= 0, Psi = {Psi:.5f} >= 0")
        # comparison with LJ on the rescaled configuration
        lamb = b and a / b
        Ya = Y * lamb
        Psia = c @ h_a(dist(Ya, Ya)) @ c
        Wa = sum((V(d) - h_a(d)).sum() for d in (dm * lamb, dn * lamb))
        check(W + Psi / 2 >= Wa + Psia / 2 - 1e-6, f"   delta_b = {W+Psi/2:.5f} >= delta_a(rescaled) = {Wa+Psia/2:.5f}")

# ---------------- 4
tau = 1 / 50
worst = 1e9
for _ in range(20000):
    s0, s1, s2 = RT.uniform(1 - tau, 1 + tau, 3)
    L0 = np.sqrt(s0)
    x = (s1 - s2 + s0) / (2 * L0)
    y = np.sqrt(s1 - x * x)
    p = np.array([x, y])
    cr = abs(p[0] * (p - [L0, 0])[1] - p[1] * (p - [L0, 0])[0])
    worst = min(worst, 4 * cr)
check(worst >= 3.394, f"Jacobian |det D(s1,s2)| a^2 >= 3.394 on random triangles (min {worst:.5f})")

# ---------------- 5  Metropolis, frozen boundary, LJ
S = lattice(a, 3.1 * a)
far = lattice(a, 40 * a)
xi = far[np.hypot(far[:, 0], far[:, 1]) > 3.1 * a]
N = len(S)


def local(X, k, p):
    d = np.sqrt(((X - p) ** 2).sum(1))
    d[k] = np.inf
    f = np.sqrt(((xi - p) ** 2).sum(1))
    return V(d[d < np.inf]).sum() + V(f).sum()


for T in (2e-3, 5e-4):
    X = S.copy()
    step = 0.9 * a * np.sqrt(T / 30)
    dE, samples, acc = 0.0, [], 0
    nsweep = 1500
    for sweep in range(nsweep):
        for k in RT.permutation(N):
            p = X[k] + step * RT.standard_normal(2)
            diff = local(X, k, p) - local(X, k, X[k])
            if diff <= 0 or RT.random() < np.exp(-diff / T):
                X[k] = p
                dE += diff
                acc += 1
        if sweep > 300:
            samples.append(dE)
    ratio = np.mean(samples) / (N * T)
    check(0.85 < ratio < 1.15, f"T={T}: N={N}, E delta/(N T) = {ratio:.3f} (acceptance {acc/(nsweep*N):.2f})")

print("R4 TEMPERATURE INDEPENDENT CHECK " + ("PASSED" if not bad else f"FAILED ({len(bad)})"))
sys.exit(1 if bad else 0)
