"""Untrusted double-precision linear programming used to choose the extra coordinates of the certificates."""
import numpy as np
import mpmath as mp
from scipy.optimize import linprog
from scipy.special import expn, gamma, gammaincc

import cardinal_system as card
from cardinal_system import kappa

mp.mp.dps = 20
_cache = {}


def nearest_node(s):
    base = np.floor(s / 12) * 12
    cand = np.array([base + d for d in [-3, 0, 1, 3, 4, 7, 9, 12]])
    idx = np.argmin(np.abs(cand - s), axis=0)
    return cand[idx, np.arange(len(s))]


def weight(s, m):
    return np.minimum((s - m) ** 2, 1.0) / (1 + 0.05 * s)


class Family:
    """F = F_particular + sum_j theta_j F_j, theta = the six extra coordinates."""

    def __init__(self, S):
        self.S = S
        v1, d1, v2, d2 = S.lj_data()
        t1v, t1d, t2v, t2d = (np.zeros((S.N, 7)) for _ in range(4))
        t1v[:, 0], t1d[:, 0], t2v[:, 0], t2d[:, 0] = v1, d1, v2, d2
        ext = np.zeros((6, 7))
        for j in range(6):
            ext[j, 1 + j] = 1
        self.a1, self.a2 = S.solve(t1v, t1d, t2v, t2d, ext)
        self.ncol = 7

    def FH(self, s, deriv=0):
        S = self.S
        s = np.atleast_1d(np.asarray(s, float))
        P = S.sp.pmat(s) if deriv == 0 else S.sp.pmat_spectral(s, deriv)
        K = S.sp.Kmat(s, deriv)
        F1 = -(P @ self.a1 + K @ self.a2)
        F2 = P @ self.a2 + K @ self.a1
        if deriv == 0:
            with np.errstate(all="ignore"):
                F1[:, 0] += card.T1(np.maximum(s, 0.05), S.tau0, S.h)[0]
            F2[:, 0] -= card.T2(s, S.tau0, S.h)[0]
        elif deriv == 2:
            e = 1e-4
            F1[:, 0] += (card.T1(s + e, S.tau0, S.h)[1] - card.T1(s - e, S.tau0, S.h)[1]) / (2 * e)
            F2[:, 0] -= (card.T2(s + e, S.tau0, S.h)[1] - card.T2(s - e, S.tau0, S.h)[1]) / (2 * e)
        return F1, F2


class Grid:
    """LP rows for the two sign conditions on a grid."""

    def __init__(self, fam, smax=60, ds=0.02, sfine=4):
        s = np.concatenate([np.arange(0.25, sfine, ds / 4), np.arange(sfine, smax, ds)])
        y = np.concatenate([np.arange(0.002, sfine, ds / 4), np.arange(sfine, smax, ds)])
        F1, _ = fam.FH(s)
        _, F2 = fam.FH(y)
        m1, m2 = nearest_node(s), nearest_node(y)
        w1, w2 = weight(s, m1), weight(y, m2)
        w2 = np.where(m2 == 0, np.minimum(y, 1.0), w2)
        k1 = np.abs(s - m1) > 0.04
        k2 = (np.abs(y - m2) > 0.04) | (m2 == 0)
        nodes = np.array([n for n in fam.S.sp.nn if n < smax], float)
        D1, D2 = fam.FH(nodes, 2)
        wn = 1 / (1 + 0.05 * nodes)
        nt = fam.ncol - 1
        rows, rhs = [], []
        for F, w, keep in ((F1, w1, k1), (F2, w2, k2)):
            rows.append(np.hstack([-F[keep, 1:], w[keep, None]]))
            rhs.append(F[keep, 0])
        for D in (D1, D2):
            rows.append(np.hstack([-D[:, 1:] / 2, wn[:, None]]))
            rhs.append(D[:, 0] / 2)
        A = np.zeros((2, nt + 1))
        A[0, 2] = 1
        A[0, -1] = 1e-3
        A[1, 5] = -1
        A[1, -1] = 1e-3
        rows.append(A)
        rhs.append(np.zeros(2))
        self.A, self.b, self.nt = np.vstack(rows), np.concatenate(rhs), nt

    def solve(self, bounds):
        obj = np.zeros(self.nt + 1)
        obj[-1] = -1
        res = linprog(obj, A_ub=self.A, b_ub=self.b, bounds=bounds + [(None, 10)], method="highs",
                      options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
        if res.status != 0:
            print("LP", res.status, res.message)
            return None, None
        return res.x[:-1], res.x[-1]

    def margin(self, th):
        r = self.b - self.A[:, :-1] @ th
        return np.min(r / np.maximum(self.A[:, -1], 1e-300))


def En(p, z):
    z = np.atleast_1d(z)
    key = (round(p, 9), z.tobytes())
    if key not in _cache:
        if abs(p - round(p)) < 1e-12 and p >= 0:
            _cache[key] = expn(int(round(p)), z)
        else:
            _cache[key] = np.array([float(mp.expint(p, x)) if x > 0 else 1 / (p - 1) for x in z])
    return _cache[key]


def kap_q(q):
    w = mp.mpf(q)
    return float(w * 6 * mp.zeta(w) * mp.dirichlet(w, [0, 1, -1]))


def pure(q):
    """the two targets of the pure power s^-q"""
    def T1(s, tau0, h):
        x = tau0 * s
        V = s ** -q * gammaincc(q, x)
        dV = -q * s ** (-q - 1.0) * gammaincc(q + 1, x)
        e = np.exp(np.pi * h * s)
        return e * V, e * (dV + np.pi * h * V)

    def T2(y, tau0, h):
        y = np.atleast_1d(np.asarray(y, float))
        z = kappa ** 2 * y / tau0
        c = tau0 ** (q - 1) / gamma(q)
        V = kappa * c * En(q, z)
        dV = -kappa ** 3 / tau0 * c * En(q - 1, z)
        e = np.exp(np.pi * h * y)
        return -e * V, -e * (dV + np.pi * h * V)

    return T1, T2


def install_diff(q, dq=1e-4):
    """make the targets of cardinal_system the q-derivative of s^-q / kappa_q"""
    Tp, Tm = pure(q + dq), pure(q - dq)
    kp, km = kap_q(q + dq), kap_q(q - dq)

    def T1(s, tau0, h):
        a, b = Tp[0](s, tau0, h), Tm[0](s, tau0, h)
        return tuple((x / kp - y / km) / (2 * dq) for x, y in zip(a, b))

    def T2(y, tau0, h):
        y = np.atleast_1d(np.asarray(y, float))
        ya = np.maximum(y, 1e-12) if q < 2.5 else y
        a, b = Tp[1](ya, tau0, h), Tm[1](ya, tau0, h)
        return tuple((x / kp - yy / km) / (2 * dq) for x, yy in zip(a, b))

    card.T1, card.T2 = T1, T2


def rows_for(qs, M=108):
    As, bs = [], []
    for q in qs:
        _cache.clear()
        install_diff(q)
        S = card.System(M=M, Nq=160)
        G = Grid(Family(S), smax=40)
        As.append(G.A)
        bs.append(G.b)
    return np.vstack(As), np.concatenate(bs)


def solve_poly(qs, data, qc, w, deg, R=30, C0=0.005):
    """extras polynomial of degree deg in xi = (q - qc)/w, maximising the margin"""
    nt = 6
    A, b = [], []
    for q, (Aq, bq) in zip(qs, data):
        xi = (q - qc) / w
        A.append(np.hstack([Aq[:, :nt] * xi ** k for k in range(deg + 1)] + [Aq[:, nt:]]))
        b.append(bq)
    A, b = np.vstack(A), np.concatenate(b)
    n = nt * (deg + 1)
    ex, eb = [], []
    for q in qs:
        xi = (q - qc) / w
        for col, sg in ((2, 1), (5, -1)):
            r = np.zeros(n + 1)
            r[[col + nt * k for k in range(deg + 1)]] = [sg * xi ** k for k in range(deg + 1)]
            ex.append(r)
            eb.append(-C0)
    A, b = np.vstack([A] + ex), np.concatenate([b, eb])
    obj = np.zeros(n + 1)
    obj[-1] = -1
    res = linprog(obj, A_ub=A, b_ub=b, bounds=[(-R, R)] * n + [(None, 1)], method="highs",
                  options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    if res.status:
        return None, res.message
    return res.x[:-1].reshape(deg + 1, nt), res.x[-1]
