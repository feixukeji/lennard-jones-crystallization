#!/usr/bin/env python
"""Independent (double precision) checks of the explicit local crystallization statements.  Does not use
verify_pair.py / verify_local_constants.py; h is evaluated from its definition by check_pair.py (product
formula and numerical Hankel transform).  The constants of the paper are re-typed here.

Usage: python check_local_constants.py
"""
import os, sys, io, contextlib, math
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv
PAIR = os.path.join(HERE, "check_pair.py")
sys.argv = [PAIR, os.path.join(HERE, "..", "certificates", "lennard_jones.json")]
ns = {"__name__": "pair_part"}
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    try:
        exec(compile(open(PAIR).read(), PAIR, "exec"), ns)
    except SystemExit:
        pass
sys.argv = argv
assert "INDEPENDENT CHECK PASSED" in buf.getvalue()
h_of, V, a, e = ns["h_of"], ns["V"], ns["a"], ns["e_tri"]
bad = []


def check(ok, msg):
    print(("ok   " if ok else "FAIL ") + msg, flush=True)
    if not ok:
        bad.append(msg)


TH = 0.4
T, SIG = 0.02, 1.0 / 16
ETA, KAPPA, K1, CSURF = 3.497e-6, 4.70, 4.01e7, 7.8e-9

# table of h for s = r^2/a^2 <= 40 (beyond that h = V up to 1e-18)
def h_s(s):
    s = np.asarray(s, float)
    with np.errstate(all="ignore"):
        out = V(a * np.sqrt(np.maximum(s, 1e-300)))
    m = s <= 40
    flat = s[m]
    if flat.size:
        u, inv = np.unique(np.round(flat, 10), return_inverse=True)
        vals = np.concatenate([h_of(a * np.sqrt(u[i:i + 4000])) for i in range(0, len(u), 4000)])
        out[m] = vals[inv]
    return out


def w_s(s):
    return V(a * np.sqrt(s)) - h_s(s)


# 1. the two new inequalities
s = np.linspace(0.02, 4 - SIG, 40001)
s = s[(np.abs(s - 1) >= T) & (np.abs(s - 3) >= T)]
ws = w_s(s)
i = np.argmin(ws)
check(ws.min() >= ETA, f"w >= eta on (0,4-sigma] off shells: min w = {ws.min():.4e} at s={s[i]:.4f} (eta={ETA:.2e})")
u = np.concatenate([np.linspace(-T, -0.002, 200), np.linspace(0.002, T, 200)])
q = w_s(1 + u) / u ** 2
check(q.min() >= KAPPA, f"w >= kappa1 (s-1)^2 on |s-1|<=0.02: min quotient {q.min():.4f} (kappa1={KAPPA})")

# 2. counting inequality, from direct-summation a, e
rho = a * math.sqrt(1 - T)
v3 = abs(V(a * math.sqrt(3 - T)))
M2 = 4 / (rho ** 2 * (a * math.sqrt(3 - T) - rho / 2) ** 4)
M3 = 4 / (rho ** 2 * (a * math.sqrt(4 - SIG) - rho / 2) ** 4)
margin = -2 * e - (5 + 10 * v3 + M3)
check(margin > 0.098 and M2 / 0.03 < 63, f"margin = {margin:.5f}, M2 = {M2:.4f}, M3 = {M3:.4f}, v3 = {v3:.6f}")
th = math.acos((1 + 3 * T) / (2 * (1 + T)))
check(7 * th > 2 * math.pi and 11 * math.acos((5 + 3 * T) / (6 + 2 * T)) > 2 * math.pi, "packing numbers 6 and 10")

# 3. |h| majorant and Lambda
h0 = -2 * e
r = np.concatenate([np.linspace(0.01, 3, 3000), np.linspace(3, 12, 3000)])
hv = np.abs(h_s((r / a) ** 2))
ub = np.minimum(h0, r ** -12 + 2 * r ** -6 + 2098 * np.exp(-math.pi * TH * (r / a) ** 2))
check(np.all(hv <= ub + 1e-9), f"|h| <= min(h(0), r^-12+2r^-6+2098 e^(-pi theta r^2/a^2)): max excess {np.max(hv-ub):.2e}")
ii, jj = np.meshgrid(np.arange(-40, 41), np.arange(-40, 41))
s_hex = ((ii ** 2 + ii * jj + jj ** 2) * (1 - T)).ravel().astype(float)
lam_actual = np.sum(np.abs(h_s(s_hex[s_hex <= 900])))
check(lam_actual <= 442, f"Lambda: hexagonal rho-packing gives {lam_actual:.3f} <= 442")

# 4. large sieve and positivity on random / clustered configurations
rng = np.random.default_rng(5)


def hmat(P, Q):
    d2 = ((P[:, None, :] - Q[None, :, :]) ** 2).sum(-1)
    return h_s(d2.ravel() / a ** 2).reshape(d2.shape)


worst_psi, worst_ratio = np.inf, 0.0
for trial in range(12):
    n = int(rng.integers(5, 60))
    X = rng.uniform(0, rng.uniform(0.5, 8), (n, 2))
    if trial % 3 == 0:
        X = np.concatenate([X, X[:5] + 0.02 * rng.standard_normal((5, 2))])   # clusters
    H = hmat(X, X)
    G = H.sum(1)
    Psi = G.sum()
    worst_psi = min(worst_psi, Psi)
    for W in (X[rng.choice(len(X), size=max(2, len(X) // 3), replace=False)], rng.uniform(-2, 10, (20, 2))):
        Gw = hmat(W, X).sum(1)
        LamW = np.abs(hmat(W, W)).sum(1).max()
        worst_ratio = max(worst_ratio, (Gw ** 2).sum() / (Psi * LamW))
check(worst_psi > -1e-6, f"Psi = sum G >= 0 (min over trials {worst_psi:.4f})")
check(worst_ratio <= 1 + 1e-9, f"large sieve: max sum_W G^2 / (Psi Lambda_W) = {worst_ratio:.4f} <= 1")


# 5. adversarial search for the counting lemma: at most five first-shell neighbours, others only in the
#    allowed shells, mutual distances >= a sqrt(1-t).  Randomised greedy filling, inner shells first.
def greedy_fill(rng, n1):
    pts = np.zeros((1, 2))

    def try_add(p):
        nonlocal pts
        if np.min(((pts - p) ** 2).sum(1)) >= rho ** 2 - 1e-12:
            pts = np.vstack([pts, p])
            return True
        return False

    got = 0
    for _ in range(400):
        if got >= n1:
            break
        ang = rng.uniform(0, 2 * math.pi)
        rr = a * math.sqrt(1 - T)
        got += try_add(rr * np.array([math.cos(ang), math.sin(ang)]))
    base = rng.uniform(0, 2 * math.pi)
    rr = a * math.sqrt(3 - T)
    for ang in base + rng.permutation(np.linspace(0, 2 * math.pi, 720, endpoint=False)):
        try_add(rr * np.array([math.cos(ang), math.sin(ang)]))
    R = math.sqrt(4 - SIG) * a
    for rad in np.arange(R + 1e-9, 8.0, 0.05):
        for ang in rng.permutation(np.linspace(0, 2 * math.pi, int(2 * math.pi * rad / 0.08), endpoint=False)):
            try_add(rad * np.array([math.cos(ang), math.sin(ang)]))
    d = np.sqrt((pts[1:] ** 2).sum(1))
    dens = 2 / (math.sqrt(3) * rho ** 2)
    tail = -2 * dens * 2 * math.pi * 8.0 ** -4 / 4          # densest possible continuation beyond 8
    return V(d).sum() + tail


best = min(greedy_fill(rng, int(n1)) for n1 in (5, 5, 5, 4, 3))
check(best >= 2 * e + 0.098, f"greedy search: min sum V = {best:.4f} >= 2e+0.098 = {2*e+0.098:.4f} "
      f"(lattice with one vacancy next to the origin: {2*e-V(a):.4f})")

# 6. propagation estimate |Phi(v)-x-Qv| <= 11 a tau d^2 on random deformations of lattice balls
B = np.array([[1, 0], [0.5, math.sqrt(3) / 2]])
n = 6
idx = [(i, j) for i in range(-n - 1, n + 2) for j in range(-n - 1, n + 2)]
idx = [(i, j) for i, j in idx if max(abs(i), abs(j), abs(i + j)) <= n + 1]
dist = np.array([max(abs(i), abs(j), abs(i + j)) for i, j in idx])
L = a * np.array(idx, float) @ B
pos = {p: k for k, p in enumerate(idx)}
NB = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
worst = 0.0
for trial in range(300):
    amp = 10 ** rng.uniform(-4, -2)
    if trial % 2:
        kv = rng.uniform(-0.5, 0.5, 2)
        phase = rng.uniform(0, 6, 2)
        disp = amp * 3 * np.sin(L @ kv[:, None] + phase)
    else:                                                   # bending: rotation angle drifting with position
        ang = amp * 0.5 * L[:, 0]
        disp = np.stack([np.cos(ang) * L[:, 0] - np.sin(ang) * L[:, 1], np.sin(ang) * L[:, 0] + np.cos(ang) * L[:, 1]], 1) - L
        disp += amp * 0.2 * a * rng.standard_normal(L.shape)
    X = L + disp
    tau = 0.0
    for k, (i, j) in enumerate(idx):
        if dist[k] > n:
            continue
        P = np.array([X[pos[i + di, j + dj]] - X[k] for di, dj in NB])
        tau = max(tau, np.abs((P ** 2).sum(1) / a ** 2 - 1).max(),
                  np.abs(((np.roll(P, -1, 0) - P) ** 2).sum(1) / a ** 2 - 1).max())
    if tau > 0.05:
        continue
    o = pos[0, 0]
    p0 = X[pos[1, 0]] - X[o]
    c, s_ = p0 / np.linalg.norm(p0)
    Q = np.array([[c, -s_], [s_, c]])
    for k in range(len(idx)):
        d = dist[k]
        if 0 < d <= n:
            worst = max(worst, np.linalg.norm(X[k] - X[o] - Q @ L[k]) / (11 * a * tau * d * d))
check(0 < worst <= 1, f"propagation: max |error| / (11 a tau d^2) = {worst:.3f} <= 1")


# 7. end-to-end on finite configurations: identity, number of non-hexagonal points, energy excess
def nonhex(X, tau=T):
    cnt = 0
    for x in X:
        P = X - x
        d = np.sqrt((P ** 2).sum(1))
        P = P[(d > 0) & (d <= 1.3 * a)]
        ok = len(P) == 6
        if ok:
            P = P[np.argsort(np.arctan2(P[:, 1], P[:, 0]))]
            ok = (np.abs((P ** 2).sum(1) / a ** 2 - 1).max() <= tau
                  and np.abs(((np.roll(P, -1, 0) - P) ** 2).sum(1) / a ** 2 - 1).max() <= tau)
        cnt += not ok
    return cnt


def energy(X):
    d = np.sqrt(((X[:, None, :] - X[None, :, :]) ** 2).sum(-1))
    return 0.5 * V(d[d > 0]).sum()


ii, jj = np.meshgrid(np.arange(-30, 31), np.arange(-30, 31))
pts = a * np.stack([ii.ravel(), jj.ravel()], 1).astype(float) @ B
pts = pts[np.argsort((pts ** 2).sum(1))]
configs = {}
for N in (1, 2, 7, 19, 61, 271):
    configs[f"disk N={N}"] = pts[:N]
C = pts[:271]
configs["vacancy"] = np.delete(C, 0, axis=0)
configs["two clusters"] = np.concatenate([pts[:91], pts[:91] + [100.0, 0]])
configs["cluster of 5 near the centre"] = np.concatenate([C, C[:5] + 0.03 * rng.standard_normal((5, 2))])
configs["line"] = np.stack([a * np.arange(40.0), np.zeros(40)], 1)
for name, X in configs.items():
    N = len(X)
    delta = energy(X) - N * e
    nh = nonhex(X)
    ok = nh >= math.sqrt(N / 10) and nh <= K1 * delta and delta >= CSURF * math.sqrt(N)
    check(ok, f"{name:28s} N={N:4d} delta={delta:11.3f} delta/sqrt N={delta/math.sqrt(N):8.3f} nonhex={nh:4d}")
    if N <= 100:
        H = hmat(X, X)
        G = H.sum(1)
        with np.errstate(all="ignore"):
            phi = V(a * np.sqrt(np.maximum(((X[:, None, :] - X[None, :, :]) ** 2).sum(-1), 1e-300) / a ** 2)) - H
        np.fill_diagonal(phi, 0)
        check(phi.min() > -1e-8 and abs(phi.sum() + G.sum() - 2 * delta) < 1e-6 * (1 + abs(delta)) and G.sum() > -1e-8,
              f"{'':28s} identity sum phi + Psi = 2 delta; w>=0, Psi={G.sum():.4f}>=0")

print("LOCAL CONSTANTS INDEPENDENT CHECK " + ("PASSED" if not bad else f"FAILED ({len(bad)})"))
sys.exit(1 if bad else 0)
