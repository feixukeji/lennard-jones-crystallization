"""Untrusted double-precision Ewald-split cardinal interpolation used to produce certificates.

Normalised coordinates (unit-covolume triangular lattice A):  b = sqrt3/2,  s = b|x|^2 = r^2/a^2,
y = b|xi|^2 (Fourier convention e^{-2 pi i x.xi}).  u(s) = e^{-pi h s} H1(s),  u^ = e^{-pi h y} H2(y).
  H1 = p1 + K p2,  H2 = p2 + K p1,
  p(s) = P(s) [C + sum_{n in N0} c_n/(s-n)^2 + d_n/(s-n)].
Targets at nodes (values and slopes):  H1 = e^{pi h s} V_S(s),  H2 = -e^{pi h y} V^_L(y).
"""
import numpy as np
import mpmath as mp
from scipy.special import expn, gammaincc, gammainc

b = np.sqrt(3) / 2
B = 4 / 3
L = [0, 1, 3, 4, 7, 9]
kappa = 2 * np.pi / np.sqrt(3)          # pi/b


def consts():
    with mp.workdps(40):
        def Z(s):
            w = mp.mpf(s) / 2
            return 6 * mp.zeta(w) * mp.dirichlet(w, [0, 1, -1])
        Z12, Z6 = Z(12), Z(6)
        a = (Z12 / Z6) ** (mp.mpf(1) / 6)
        return float(a), float(-Z6 ** 2 / (2 * Z12))


A_LAT, E_TRI = consts()
A12 = A_LAT ** -12
A6 = A_LAT ** -6

# sine product coefficients
def _sine_coeffs():
    w = np.array([1.0 + 0j])
    for a in L:
        r = np.exp(1j * np.pi * a / 6)
        fac = np.array([r * r, -2 * r, 1.0])          # (w - r)^2, ascending powers
        w = np.convolve(w, fac)
    # overall factor: prod (2 sin(pi(s-a)/12))^2 = w^{-6} prod (w - r)^2  (up to unit scalar)
    return w                                           # index k <-> frequency l = k - 6


_pc = _sine_coeffs()
_phase = np.prod([(-1.0 / (1j * np.exp(1j * np.pi * a / 12))) ** 2 for a in L])   # sin x = (e^{ix}-e^{-ix})/2i
PL = {l: complex(_pc[l + 6] * _phase) for l in range(-6, 7)}


def P_direct(s):
    out = np.ones_like(s, dtype=float)
    for a in L:
        out *= (2 * np.sin(np.pi * (s - a) / 12)) ** 2
    return out


def nodes_upto(M):
    return [n for n in range(1, M + 1) if n % 12 in L]


def QD(a):
    Q = (np.pi / 6) ** 2
    D = 0.0
    for d in L:
        if d != a:
            Q *= (2 * np.sin(np.pi * (a - d) / 12)) ** 2
            D += 1 / np.tan(np.pi * (a - d) / 12)
    return Q, D * np.pi / 6


QDT = {a: QD(a) for a in L}


class Spectral:
    """K operator by Gauss-Legendre quadrature of the folded spectral measure."""

    def __init__(self, M, h=0.4, Nq=240):
        self.h = h
        self.M = M
        self.n0 = [0] + nodes_upto(M)             # input nodes
        self.nn = nodes_upto(M)                   # equation nodes
        x, w = np.polynomial.legendre.leggauss(Nq)
        ts, ws, js = [], [], []
        for j in range(1, 7):
            ts.append((j - 1) / 6 + (x + 1) / 12)
            ws.append(w / 12)
            js.append(np.full(Nq, j))
        t = np.concatenate(ts); wq = np.concatenate(ws); jj = np.concatenate(js)
        atoms_t = np.arange(7) / 6
        self.t = np.concatenate([t, atoms_t])
        nt = len(t)
        n0 = np.array(self.n0, float)
        K0 = len(n0)
        # mass matrix W: rows = spectral points, cols = [c_n (K0), d_n (K0), C]
        W = np.zeros((nt + 7, 2 * K0 + 1), complex)
        for j in range(1, 7):
            idx = np.where(jj == j)[0]
            tt = t[idx]
            phase_n = np.exp(1j * np.pi * np.outer(tt, 0 * n0))
            E = np.zeros((len(tt), K0), complex)       # sum_l P_l e^{i pi t_l n} e^{-i pi t n}
            Ec = np.zeros((len(tt), K0), complex)      # sum_l (t_l - t) P_l ...
            for l in range(j, 7):
                tl = l / 6
                ph = np.exp(1j * np.pi * np.outer(tl - tt, n0))
                E += PL[l] * ph
                Ec += PL[l] * (tl - tt)[:, None] * ph
            W[idx, :K0] = 2 * np.pi * (-np.pi) * Ec * wq[idx, None]
            W[idx, K0:2 * K0] = 2 * np.pi * 1j * E * wq[idx, None]
        for j in range(7):
            W[nt + j, 2 * K0] = (1 if j == 0 else 2) * PL[j]
        self.W = W
        self.K0 = K0
        tt = self.t
        self.z = -B / (tt + 1j * h) - 1j * h
        self.lam = 1j / (b * (tt + 1j * h))

    def Kmat(self, s, deriv=0):
        """matrix mapping full coefficient vector to (K p)^(deriv)(s)"""
        s = np.atleast_1d(np.asarray(s, float))
        E = np.exp(1j * np.pi * np.outer(s, self.z)) * self.lam[None, :]
        if deriv:
            E = E * (1j * np.pi * self.z[None, :]) ** deriv
        return (E @ self.W).real

    def pmat_spectral(self, s, deriv=0):
        s = np.atleast_1d(np.asarray(s, float))
        E = np.exp(1j * np.pi * np.outer(s, self.t))
        if deriv:
            E = E * (1j * np.pi * self.t[None, :]) ** deriv
        return (E @ self.W).real

    # stable cardinal evaluation
    def pmat(self, s):
        s = np.atleast_1d(np.asarray(s, float))
        n0 = self.n0
        K0 = len(n0)
        out = np.zeros((len(s), 2 * K0 + 1))
        P = P_direct(s)
        out[:, 2 * K0] = P
        for i, n in enumerate(n0):
            u = s - n
            a0 = n % 12
            prod = (np.pi / 6 * np.sinc(u / 12)) ** 2       # (2 sin(pi u/12)/u)^2
            for d in L:
                if d != a0:
                    prod = prod * (2 * np.sin(np.pi * (s - d) / 12)) ** 2
            out[:, i] = prod                                 # P/(s-n)^2
            out[:, K0 + i] = prod * u                        # P/(s-n)
        return out


def T1(s, tau0, h):
    """direct target e^{pi h s} V_S(s) and derivative"""
    x = tau0 * s
    V = A12 * s ** -6.0 * gammaincc(6, x) - 2 * A6 * s ** -3.0 * gammaincc(3, x)
    dV = -6 * A12 * s ** -7.0 * gammaincc(7, x) + 6 * A6 * s ** -4.0 * gammaincc(4, x)
    e = np.exp(np.pi * h * s)
    return e * V, e * (dV + np.pi * h * V)


def VLhat(y, tau0):
    y = np.asarray(y, float)
    z = kappa ** 2 * y / tau0
    return kappa * (A12 * tau0 ** 5 * expn(6, z) / 120 - A6 * tau0 ** 2 * expn(3, z))


def dVLhat(y, tau0):
    y = np.asarray(y, float)
    z = kappa ** 2 * y / tau0
    return -kappa ** 3 * (A12 * tau0 ** 4 * expn(5, z) / 120 - A6 * tau0 * expn(2, z))


def T2(y, tau0, h):
    e = np.exp(np.pi * h * y)
    V = VLhat(y, tau0); dV = dVLhat(y, tau0)
    return -e * V, -e * (dV + np.pi * h * V)


def VL0(tau0):
    return A12 * tau0 ** 6 / 720 - A6 * tau0 ** 3 / 3


class System:
    """Solve the coupled node equations; return affine map (extras, node data) -> coefficient lists."""

    def __init__(self, M=96, h=0.4, tau0=kappa, Nq=240):
        self.sp = sp = Spectral(M, h, Nq)
        self.tau0 = tau0
        self.h = h
        nn = sp.nn
        N = len(nn)
        K0 = sp.K0
        self.N = N
        m = np.array(nn, float)
        K = sp.Kmat(m); dK = sp.Kmat(m, 1)
        Q = np.array([QDT[n % 12][0] for n in nn]); D = np.array([QDT[n % 12][1] for n in nn])
        self.Q, self.D = Q, D
        # jet projection of K p at nodes:  (c,d) coordinates
        J = np.vstack([K / Q[:, None], (dK - D[:, None] * K) / Q[:, None]])      # (2N) x (2K0+1)
        pos = list(range(1, K0)) + list(range(K0 + 1, 2 * K0))
        ext = [0, K0, 2 * K0]
        self.pos, self.ext = pos, ext
        S = -J[:, pos]
        Se = -J[:, ext]
        Lm = np.block([[np.eye(2 * N), -S], [-S, np.eye(2 * N)]])
        self.Lm = Lm
        self.Se = Se

    def target(self, val, der):
        return np.concatenate([val / self.Q, (der - self.D * val) / self.Q])

    def solve(self, t1v, t1d, t2v, t2d, ext):
        """ext: (6, ncols) ; t*: (N, ncols).  returns full coefficient arrays (2K0+1, ncols) for lists 1,2"""
        N, K0 = self.N, self.sp.K0
        ncol = ext.shape[1]
        rhs = np.zeros((4 * N, ncol))
        for k in range(ncol):
            g1 = self.target(t1v[:, k], t1d[:, k]) + self.Se @ ext[3:, k]
            g2 = self.target(t2v[:, k], t2d[:, k]) + self.Se @ ext[:3, k]
            rhs[:, k] = np.concatenate([g1, g2])
        a = np.linalg.solve(self.Lm, rhs)
        out = []
        for i in range(2):
            full = np.zeros((2 * K0 + 1, ncol))
            full[self.pos] = a[2 * N * i:2 * N * (i + 1)]
            full[self.ext] = ext[3 * i:3 * i + 3]
            out.append(full)
        return out

    def lj_data(self):
        m = np.array(self.sp.nn, float)
        v1, d1 = T1(m, self.tau0, self.h)
        v2, d2 = T2(m, self.tau0, self.h)
        return v1, d1, v2, d2
