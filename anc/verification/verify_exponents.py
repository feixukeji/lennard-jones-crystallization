#!/usr/bin/env python
"""Rigorous verification of the monotonicity of the interpolating function in the exponent q = n/2
on one interval [q_lo, q_hi] with 1 <= q_lo and width at most 1 (q_hi = 2 if q_lo = 1).

Usage: python verify_exponents.py certificates/exponents/q_05_06.json

D_q = exact interpolant of the q-derivative of the targets of r^{-2q}/kappa_q, kappa_q = q Z(2q), with the
extra coordinates d(q) of the certificate (piecewise polynomial in q).  Proved here:
D F1 > 0 off the node set and D F2 > 0 off the nodes and 0, for all q in [q_lo, q_hi]
(q = 1 is understood as the continuous limit).  For q_lo = 1:
  * 1/(Gamma(q) kappa_q) = (q-1) rho1(q), rho1(q) = 1/(6 Gamma(q+1) f(q)), f(q) = (q-1) zeta(q) L(q, chi_-3):
    f is entire and Re f > 0 on the boundary of the Bernstein ellipse, hence f has no zero inside it;
    sup |1/N_q| and sup |rho1| on the ellipse are bounded on its boundary (maximum principle);
  * the two estimates at the origin are written in rho1, rho1', since beta_q = d/dq log N_q is singular at q = 1.
"""
import json, sys, time, argparse, math
from fractions import Fraction
from flint import arb, acb, arb_mat, acb_mat, arb_series, fmpq, ctx

ap = argparse.ArgumentParser()
ap.add_argument("cert")
ap.add_argument("--keep-going", action="store_true")
ap.add_argument("--prec", type=int, default=160)
ap.add_argument("--part", default="all", help="all, or side1, side2 (cells of one side only), or rest (no cells)")
args = ap.parse_args()
ctx.prec = args.prec

T0 = time.time()
FAILS = []


def log(*a):
    print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)


def require(cond, msg):
    if not cond:
        FAILS.append(msg)
        log("FAIL:", msg)
        if not args.keep_going:
            print("VERIFICATION FAILED")
            sys.exit(1)


def Q_(x):
    f = Fraction(x)
    return fmpq(f.numerator, f.denominator)


PI = arb.pi()
I = acb(0, 1)

# ---------------------------------------------------------------- certificate
cert = json.load(open(args.cert))
qlo, qhi = Q_(cert["qlo"]), Q_(cert["qhi"])
J = int(cert["J"])
M = int(cert["M"])
Nq = int(cert["Nq"])
K = int(cert.get("K", 24))
qc, w = (qlo + qhi) / 2, (qhi - qlo) / 2
RHOE = fmpq(4)                                    # Bernstein ellipse parameter
h = fmpq(2, 5)
require(J >= 16 and M >= 120 and Nq >= 80 and K >= 20, "discretisation parameters too small")
LOW = qlo < 2
require(w > 0 and w <= fmpq(1, 2) and (qlo >= 2 or (qlo == 1 and qhi == 2)), "need qlo >= 2 and width at most 1, or [1,2]")
DLT = [[Q_(x) for x in row] for row in cert["d"]]          # d(q) = sum_p DLT[p] xi^p   (6 extras)
deg = len(DLT) - 1
require(0 <= deg <= 3, "extras degree")
# extras of a_k:  d(q) = sum_k ext_k T_k'(xi)/w
ext = [[fmpq(0)] * 6 for _ in range(J + 1)]
for r in range(6):
    d0, d1, d2, d3 = [DLT[p][r] if p <= deg else fmpq(0) for p in range(4)]
    ext[1][r] = w * (d0 + d2 / 4)                 # xi^2 = (T3' + 3 T1')/12
    ext[2][r] = w * (d1 / 4 + d3 / 8)             # xi^3 = (T4' + 4 T2')/32
    ext[3][r] = w * d2 / 12
    ext[4][r] = w * d3 / 32

b = arb(3).sqrt() / 2
BB = fmpq(4, 3)
kappa = 2 * PI / arb(3).sqrt()
tau0 = kappa
hh = arb(h)
lamz = kappa ** 2 / tau0
rate1 = tau0 - PI * hh
rate2 = lamz - PI * hh
require(rate1 > 1 and rate2 > 1, "rates")

LSET = [0, 1, 3, 4, 7, 9]
nodes = [n for n in range(1, M + 1) if n % 12 in LSET]
N0 = [0] + nodes
NN = len(nodes)
require(cert["nodes"] == nodes, "node list mismatch")

fact = [arb(1)]
for k in range(1, 80):
    fact.append(fact[-1] * k)


# ---------------------------------------------------------------- lattice zeta, normalisation
def L_chi_series(s):
    return (arb_series([3]).log() * (-s)).exp() * (s.zeta(arb(1) / 3) - s.zeta(arb(2) / 3))


def Z2q(q):
    """Z(2q) = 6 zeta(q) L(q, chi_-3)"""
    return 6 * q.zeta() * (q.zeta(arb(1) / 3) - q.zeta(arb(2) / 3)) / arb(3) ** q


def Nq_of(q):
    return (q + 1).gamma() * Z2q(q)              # Gamma(q) kappa_q


def beta_of(q):
    """beta_q = d/dq log N_q = psi(q+1) + zeta'/zeta(q) + L'/L(q)"""
    ctx.cap = 2
    s = arb_series([q, 1])
    zs = s.zeta().coeffs()
    hs = (s.zeta(arb(1) / 3) - s.zeta(arb(2) / 3)).coeffs()
    return (q + 1).digamma() + zs[1] / zs[0] + hs[1] / hs[0] - arb(3).log()


# ---------------------------------------------------------------- sine product and node constants
poly = [acb(1)]
for a in LSET:
    r = (I * PI * a / 6).exp()
    fac = [r * r, -2 * r, acb(1)]
    new = [acb(0)] * (len(poly) + 2)
    for i1, x in enumerate(poly):
        for i2, y in enumerate(fac):
            new[i1 + i2] += x * y
    poly = new
ph = acb(1)
for a in LSET:
    ph *= (-1 / (I * (I * PI * a / 12).exp())) ** 2
Pl = {l: poly[l + 6] * ph for l in range(-6, 7)}


def Pprod(s):
    out = arb(1)
    for a in LSET:
        out *= (2 * (PI * (s - a) / 12).sin()) ** 2
    return out


v = sum((Pl[l] * (I * PI * l * arb("0.37") / 6).exp() for l in range(-6, 7)), acb(0))
require((v.real - Pprod(arb("0.37"))).abs_upper() < arb("1e-30"), "sine product coefficients")
QD = {}
for a in LSET:
    Qa = (PI / 6) ** 2
    Da = arb(0)
    for d in LSET:
        if d != a:
            x = PI * (a - d) / 12
            Qa *= (2 * x.sin()) ** 2
            Da += x.cos() / x.sin()
    QD[a] = (Qa, Da * PI / 6)
    require(Qa > arb("1.75") and QD[a][1].abs_upper() < arb(fmpq(53, 25)), "Q_a, D_a bounds")
for lo_, hi_ in ((0, 1), (1, 3), (3, 4), (4, 7), (7, 9), (9, 12)):
    require(Pprod(arb(fmpq(lo_ + hi_, 2))) / arb(fmpq(hi_ - lo_, 2)) ** 2 > arb("0.68"), "barrier at midpoint")


# ---------------------------------------------------------------- kernel bounds (h = 2/5); same as verify.py
def lam_of(t):
    return I / (b * (t + I * hh))


def z_of(t):
    return -arb(BB) / (t + I * hh) - I * hh


require(abs(lam_of(arb(0))) < 3 and abs(z_of(arb(0))) < 3, "lambda,z at 0")
require(PI * z_of(arb(1)).imag > arb("0.187") and PI * z_of(arb(fmpq(5, 6))).imag > arb("0.70"), "damping exponents")
require(abs(lam_of(arb(fmpq(5, 6)))) < arb("1.25") and abs(z_of(arb(fmpq(5, 6)))) < arb("1.32"), "last interval bounds")
require(2 * PI * hh * arb(BB) / (1 + hh ** 2) ** 2 > arb("2.48"), "slope of damping at t=1")
require(1 / (b * (hh - arb(1) / 6)) < 5 and arb(BB) / (hh - arb(1) / 6) + hh < arb("6.2"), "disk bounds")
for j in range(1, 7):
    u = arb(fmpq(2 * j - 1, 12))
    require(arb(BB) * (hh - arb(1) / 6) / (u * u + hh * hh - arb(1) / 36) - hh > arb("-0.081"), "disk bound Im z")
Qmin = arb("1.75")


def Upsilon(r, wv, cv):
    return (800 * (wv + cv) * (-arb("0.70") * r).exp() / (1 - (-arb("0.70")).exp())
            + arb("5.3") * (arb("2.54") * wv / r + 2 * cv) * (-arb("0.187") * r).exp() / (1 - (-arb("0.187")).exp()))


# ---------------------------------------------------------------- q-interpolation data
alpha_e = w * (RHOE + 1 / RHOE) / 2              # semi-axes of the ellipse (in q)
beta_e = w * (RHOE - 1 / RHOE) / 2
sig1, sig2 = arb(qc - alpha_e), arb(qc + alpha_e)
require(sig1 > (0 if LOW else 1), "ellipse must stay in Re q > 0 (low interval) resp. Re q > 1")
cauchy_r = arb(alpha_e - w)                      # disk about any q in [qlo,qhi] inside the ellipse
epsJ = arb(0)
for k in range(J + 1, J + 121):
    epsJ += arb(RHOE) ** (-k) * (k * k + J * J)
epsJ = (2 * epsJ / arb(w) * arb("1.001")).upper()
if not LOW:
    # sup over the ellipse of 1/|Gamma(q) kappa_q| = 1/|Gamma(q+1) Z(2q)|:
    #   |1/(zeta L)(q)| <= (zeta(sigma)/zeta(2 sigma))^2,  |Gamma(x+iy)| >= Gamma(x)/sqrt(cosh pi y) (x>=1/2)
    require(sig1 + 1 >= 2, "Gamma increasing")
    Rsup = ((PI * arb(beta_e)).cosh().sqrt() / (sig1 + 1).gamma() * (sig1.zeta() / (2 * sig1).zeta()) ** 2 / 6).upper()
    R1sup = None
else:
    # boundary of the ellipse covered by NARC balls
    NARC = 2000
    Rsup, R1sup = arb(0), arb(0)
    for k in range(NARC):
        th = PI * (2 * k + 1) / NARC + arb(0, (PI / NARC).upper())
        qz = acb(arb(qc) + arb(alpha_e) * th.cos(), arb(beta_e) * th.sin())
        f = (qz - 1) * qz.zeta() * (acb(3) ** (-qz)) * (qz.zeta(acb(1) / 3) - qz.zeta(acb(2) / 3))
        require(f.real > 0, "Re f > 0 on the ellipse")
        r1 = 1 / (6 * (qz + 1).gamma() * f)
        Rsup = max(Rsup, abs((qz - 1) * r1).upper(), key=lambda t: t)
        R1sup = max(R1sup, abs(r1).upper(), key=lambda t: t)
    log(f"ellipse boundary: Re f > 0, sup|1/N_q| <= {Rsup.str(5)}, sup|rho1| <= {R1sup.str(5)}")
log(f"q in [{qlo}, {qhi}]  J={J}  eps_J={epsJ.str(3)}  R={Rsup.str(4)}  d-degree {deg}")

XI = [(PI * (2 * i + 1) / (2 * J + 2)).cos() for i in range(J + 1)]
QS = [arb(qc) + arb(w) * x for x in XI]
NQS = [Nq_of(q) for q in QS]
BETAS = None
DCT = arb_mat([[2 * (PI * k * (2 * i + 1) / (2 * J + 2)).cos() / (J + 1) for i in range(J + 1)] for k in range(1, J + 1)])


def gam_up(a, x):
    return x.gamma_upper(a)


def target_taylor(side, c, order):
    """matrix (order+1) x (J+1): Taylor coefficients at c of the targets T1 (side 0) or T2 (side 1) at q_i"""
    ca = arb(c)
    ex = (PI * hh * ca).exp()
    E = [ex * (PI * hh) ** a / fact[a] for a in range(order + 1)]
    cols = []
    for i, q in enumerate(QS):
        if side == 0:
            x = tau0 * ca
            G = gam_up(q, x)
            xa = x ** q * (-x).exp()
            f = []
            a_ = q
            pw = ca ** (-q)
            for bb in range(order + 1):
                f.append(pw * G / fact[bb] / NQS[i])
                G = a_ * G + xa
                xa = xa * x
                a_ = a_ + 1
                pw = -pw / ca
        else:
            z = lamz * ca
            Ev = z.expint(q)
            em = (-z).exp()
            f = []
            p = q
            pref = kappa * tau0 ** (q - 1) / NQS[i]
            pw = arb(1)
            for bb in range(order + 1):
                f.append(-pref * pw * Ev / fact[bb])
                Ev = (em - (p - 1) * Ev) / z
                p = p - 1
                pw = pw * (-lamz)
        cols.append([sum((E[a] * f[k - a] for a in range(k + 1)), arb(0)) for k in range(order + 1)])
    return arb_mat([[cols[i][k] for i in range(J + 1)] for k in range(order + 1)])


def Mbound(side, s, order, s_hi=None):
    """list M_0..M_order: sup over the ellipse of |j-th Taylor coefficient| of T at any point of [s, s_hi]"""
    ca = arb(s)
    top = ca if s_hi is None else arb(s_hi)
    ex = (PI * hh * top).exp()
    E = [ex * (PI * hh) ** a / fact[a] for a in range(order + 1)]
    f = []
    if side == 0:
        x = tau0 * ca
        for bb in range(order + 1):
            pmax = max((ca ** (-sig1 - bb)).upper(), (ca ** (-sig2 - bb)).upper())
            g2 = gam_up(sig2 + bb, x) if x >= 1 else max((sig1 + bb).gamma().upper(), (sig2 + bb).gamma().upper(), key=lambda t: t)
            f.append(Rsup * pmax * g2 / fact[bb])
    else:
        z = lamz * ca
        Ev = z.expint(sig1)
        em = (-z).exp()
        p = sig1
        pref = Rsup * kappa * tau0 ** (sig2 - 1)
        pw = arb(1)
        for bb in range(order + 1):
            f.append(pref * pw * Ev / fact[bb])
            Ev = (em - (p - 1) * Ev) / z
            p = p - 1
            pw = pw * lamz
    return [sum((E[a] * f[k - a] for a in range(k + 1)), arb(0)).upper() for k in range(order + 1)]


# ---------------------------------------------------------------- quadrature and spectral masses
gl = [arb.legendre_p_root(Nq, k, weight=True) for k in range(Nq)]
TQ, WQ, JQ = [], [], []
for j in range(1, 7):
    u = arb(fmpq(2 * j - 1, 12))
    for x, wg in gl:
        TQ.append(u + x / 12)
        WQ.append(wg / 12)
        JQ.append(j)
NQ = len(TQ)
TP = TQ + [arb(fmpq(j, 6)) for j in range(7)]
NT = len(TP)
quad_base = arb(1) / 3 / arb(2) ** (2 * Nq - 1)
LAM = [lam_of(t) for t in TP]
ZZ = [z_of(t) for t in TP]


def read_list(name, i, k):
    c = [arb(ext[k][3 * i])] + [arb(float.fromhex(x)) for x in cert[name][k - 1]["c"]]
    d = [arb(ext[k][3 * i + 1])] + [arb(float.fromhex(x)) for x in cert[name][k - 1]["d"]]
    require(len(c) == len(N0) and len(d) == len(N0), "coefficient list length")
    return c, d, arb(ext[k][3 * i + 2])


require(len(cert["list1"]) == J and len(cert["list2"]) == J, "need J coefficient lists")
lists = [[read_list(name, i, k) for k in range(1, J + 1)] for i, name in enumerate(("list1", "list2"))]

alpha, betat = {}, {}
for j in range(1, 7):
    for n in N0:
        sa, sb = acb(0), acb(0)
        for l in range(j, 7):
            vv = Pl[l] * (I * PI * fmpq(l * n, 6)).exp()
            sa += vv
            sb += vv * fmpq(l, 6)
        alpha[j, n], betat[j, n] = sa, sb
phase = [[(-I * PI * TQ[q] * n).exp() for n in N0] for q in range(NQ)]
log("quadrature and phases done")


def mass_matrix(i):
    """NT x J complex matrix of spectral masses of the lists i, k=1..J"""
    out = [[None] * J for _ in range(NT)]
    for j in range(1, 7):
        qs = range((j - 1) * Nq, j * Nq)
        X = []
        for i0, n in enumerate(N0):
            row = []
            for k in range(J):
                cl, dl, _ = lists[i][k]
                row.append(-PI * cl[i0] * betat[j, n] + I * dl[i0] * alpha[j, n])
            for k in range(J):
                cl = lists[i][k][0]
                row.append(PI * cl[i0] * alpha[j, n])
            X.append(row)
        R = acb_mat([phase[q] for q in qs]) * acb_mat(X)
        for r_, q in enumerate(qs):
            f = 2 * PI * WQ[q]
            for k in range(J):
                out[q][k] = f * (R[r_, k] + TQ[q] * R[r_, J + k])
    for j in range(7):
        for k in range(J):
            out[NQ + j][k] = (1 if j == 0 else 2) * Pl[j] * lists[i][k][2]
    return out


MU = [mass_matrix(0), mass_matrix(1)]
log("spectral masses done")


def disk_bound(cl, dl):
    ex_ = [(PI * n / 6).exp() for n in N0]
    sc = sum((abs(cl[i]) * ex_[i] for i in range(len(N0))), arb(0))
    sd = sum((abs(dl[i]) * ex_[i] for i in range(len(N0))), arb(0))
    tot = arb(0)
    for j in range(1, 7):
        u = fmpq(2 * j - 1, 12)
        fc = sum((abs(Pl[l]) * arb(fmpq(l, 6) - u + fmpq(1, 6)) for l in range(j, 7)), arb(0))
        fd = sum((abs(Pl[l]) for l in range(j, 7)), arb(0))
        tot += 2 * PI * (PI * fc * sc + fd * sd)
    return tot.upper()


BD = [[disk_bound(lists[i][k][0], lists[i][k][1]) for k in range(J)] for i in range(2)]
norms = [[sum((abs(x) for x in lists[i][k][0]), arb(0)) + sum((abs(x) for x in lists[i][k][1]), arb(0)) for k in range(J)] for i in range(2)]
Cabs = [[abs(lists[i][k][2]) for k in range(J)] for i in range(2)]

# ---------------------------------------------------------------- finite block inverse (independent of q)
W_rows = []
for q in range(NQ):
    j = JQ[q]
    f = 2 * PI * WQ[q]
    W_rows.append([f * phase[q][i + 1] * (-PI * betat[j, n] + TQ[q] * PI * alpha[j, n]) for i, n in enumerate(nodes)]
                  + [f * phase[q][i + 1] * I * alpha[j, n] for i, n in enumerate(nodes)])
KV = [[LAM[q] * (I * PI * ZZ[q] * mm).exp() for q in range(NQ)] for mm in nodes]
KD = [[KV[r][q] * I * PI * ZZ[q] for q in range(NQ)] for r in range(NN)]
Wm = acb_mat(W_rows)
KWv = acb_mat(KV) * Wm
KWd = acb_mat(KD) * Wm
Dm = arb_mat(2 * NN, 2 * NN)
ex_n = [(PI * n / 6).exp() for n in nodes]
for r, mm in enumerate(nodes):
    Qa, Da = QD[mm % 12]
    em = (arb("0.081") * PI * mm).exp()
    for col in range(2 * NN):
        err = quad_base * 6 * 5 * 220 * ex_n[col % NN] * em
        vv = KWv[r, col].real + arb(0, err.abs_upper())
        dv = KWd[r, col].real + arb(0, (err * arb("6.2") * PI).abs_upper())
        Dm[r, col] = -vv / Qa
        Dm[NN + r, col] = -(dv - Da * vv) / Qa
del W_rows, Wm, KWv, KWd, KD, KV
Id = arb_mat(2 * NN, 2 * NN)
for i in range(2 * NN):
    Id[i, i] = 1


def col_norm(Mx):
    n = Mx.nrows()
    best = arb(0)
    for c in range(Mx.ncols()):
        s = sum((abs(Mx[r, c]) for r in range(n)), arb(0)).upper()
        if s > best:
            best = s
    return best


NI = (col_norm((Id - Dm).inv()) + col_norm((Id + Dm).inv())).upper()
require(NI.is_finite() and NI < 1000, "finite block inverse")
log("||L_FF^-1||_1 <=", NI.str(8))
S_FT = arb(4000)
dlt = Upsilon(M + 1, arb(1), arb(0)).upper()
denom = 1 - dlt - dlt * NI * S_FT
require(denom > arb("0.5"), "Schur complement not small")


def solve_bound(rF, rT):
    uT = ((rT + dlt * NI * rF) / denom).upper()
    uF = (NI * (rF + S_FT * uT)).upper()
    return (uF + uT).upper()


# ---------------------------------------------------------------- residuals of the a_k at the nodes
TPm = [[(I * PI * t * mm).exp() for t in TP] for mm in nodes]
KPm = [[LAM[q] * (I * PI * ZZ[q] * mm).exp() for q in range(NT)] for mm in nodes]
MUm = [acb_mat(MU[0]), acb_mat(MU[1])]
Av = acb_mat(TPm)
Ad = acb_mat([[TPm[r][q] * I * PI * TP[q] for q in range(NT)] for r in range(NN)])
Kv = acb_mat(KPm)
Kd = acb_mat([[KPm[r][q] * I * PI * ZZ[q] for q in range(NT)] for r in range(NN)])
Hv = [Av * MUm[i] + Kv * MUm[1 - i] for i in range(2)]
Hd = [Ad * MUm[i] + Kd * MUm[1 - i] for i in range(2)]
del Av, Ad, Kv, Kd, TPm, KPm
log("node values of the reference lists done")
resF = [arb(0)] * J
for r, mm in enumerate(nodes):
    Qa, Da = QD[mm % 12]
    ea, eb = (PI * mm / 6).exp(), (arb("0.081") * PI * mm).exp()
    for i in range(2):
        tm = target_taylor(i, mm, 1)                       # 2 x (J+1)
        cf = tm * DCT.transpose()                          # 2 x J
        for k in range(J):
            e0 = quad_base * (ea * BD[i][k] + 5 * eb * BD[1 - i][k])
            e1 = quad_base * (PI * arb(fmpq(13, 12)) * ea * BD[i][k] + 5 * arb("6.2") * PI * eb * BD[1 - i][k])
            v0 = Hv[i][r, k].real + arb(0, e0.abs_upper())
            v1 = Hd[i][r, k].real + arb(0, e1.abs_upper())
            r0 = (cf[0, k] - v0) / Qa
            r1 = (cf[1, k] - v1 - Da * (cf[0, k] - v0)) / Qa
            resF[k] += abs(r0) + abs(r1)
del Hv, Hd
# tail residual of a_k: |J c_k| beyond M (targets are tiny there) plus Upsilon
tail_t = arb(0)
# Mbound(s) behaves like s^a e^{-rate s} with a < 2, so for n > M the ratio of consecutive values is < e^{-(rate-1)}
for i in range(2):
    mb = Mbound(i, M + 1, 1)
    rate = rate1 if i == 0 else rate2
    tail_t += 2 * (arb("3.12") * mb[0] + mb[1]) / Qmin / (1 - (-(rate - 1)).exp())
tail_t = (4 * tail_t).upper()     # factor: |c_k| <= 2 max_i |T(q_i)| and both c-,d-coordinates
DK = []
for k in range(J):
    wk = norms[0][k] + norms[1][k]
    ck = Cabs[0][k] + Cabs[1][k]
    DK.append(solve_bound(resF[k].upper(), (tail_t + Upsilon(M + 1, wk, ck)).upper()))
# interpolation error of the targets:  |d/dq (T - I_J T)| <= M eps_J  at every node
rFI, rTI = arb(0), arb(0)
for mm in nodes:
    Qa, Da = QD[mm % 12]
    for i in range(2):
        mb = Mbound(i, mm, 1)
        rFI += (mb[0] * (1 + abs(Da)) + mb[1]) / Qa * epsJ
for i in range(2):
    mb = Mbound(i, M + 1, 1)
    rate = rate1 if i == 0 else rate2
    rTI += (arb("3.12") * mb[0] + mb[1]) / Qmin / (1 - (-(rate - 1)).exp()) * epsJ
DI = solve_bound(rFI.upper(), rTI.upper())
tp = [arb(k * k) / arb(w) for k in range(1, J + 1)]          # sup |T_k'|/w
DTOT = (DI + sum((DK[k] * tp[k] for k in range(J)), arb(0))).upper()
log(f"residual finite max {max((x.upper() for x in resF), key=lambda t: t).str(3)}; list error: interpolation {DI.str(3)}, total {DTOT.str(3)}")
require(DTOT < arb("1e-4"), "correction too large")

# norms of the exact D lists (uniformly in q)
NORM = [(sum((norms[i][k] * tp[k] for k in range(J)), arb(0)) + DTOT).upper() for i in range(2)]
CMAX = [sum((abs(arb(DLT[p][3 * i + 2])) for p in range(deg + 1)), arb(0)).upper() for i in range(2)]
V_i = [36 * NORM[i] + 25 * CMAX[i] for i in range(2)]


def rem_H(i, rho, der):
    r = arb(rho)
    n0_ = K + 1 - der
    f = (PI ** der * (PI * r) ** n0_ * V_i[i] + 3 * (3 * PI) ** der * (3 * PI * r) ** n0_ * V_i[1 - i]) / fact[n0_]
    q = 3 * PI * r / (n0_ + 1)
    require(q < arb("0.5"), "remainder ratio")
    return (f / (1 - q)).upper()


# ---------------------------------------------------------------- Taylor matrices of H
def taylor_matrix(vals, lead):
    rows = []
    cur = list(lead)
    for k in range(K + 1):
        rows.append(cur)
        cur = [cur[q] * vals[q] / (k + 1) for q in range(NT)]
    return acb_mat(rows)


AM = taylor_matrix([I * PI * t for t in TP], [acb(1)] * NT)
BM = taylor_matrix([I * PI * z for z in ZZ], LAM)
_Hc = {}


def H_taylor(c):
    """two (K+1) x J real matrices: Taylor coefficients at c of H1, H2 of the reference lists a_k (quadrature
    error included)"""
    if c in _Hc:
        return _Hc[c]
    ca = arb(c)
    e1 = [(I * PI * t * ca).exp() for t in TP]
    e2 = [(I * PI * z * ca).exp() for z in ZZ]
    va = [acb_mat([[MU[i][q][k] * e1[q] for k in range(J)] for q in range(NT)]) for i in range(2)]
    vb = [acb_mat([[MU[i][q][k] * e2[q] for k in range(J)] for q in range(NT)]) for i in range(2)]
    out = []
    ea, eb = (PI * ca / 6).exp(), (arb("0.081") * PI * ca).exp()
    qa = [quad_base * (PI * arb(fmpq(13, 12))) ** k / fact[k] * ea for k in range(K + 1)]
    qb = [quad_base * 5 * (arb("6.2") * PI) ** k / fact[k] * eb for k in range(K + 1)]
    for i in range(2):
        A1 = AM * va[i]
        B1 = BM * vb[1 - i]
        out.append([[A1[k, c_].real + B1[k, c_].real + arb(0, (qa[k] * BD[i][c_] + qb[k] * BD[1 - i][c_]).abs_upper())
                     for c_ in range(J)] for k in range(K + 1)])
    res = (arb_mat(out[0]), arb_mat(out[1]))
    _Hc[c] = res
    if len(_Hc) > 400:
        _Hc.pop(next(iter(_Hc)))
    return res


sol_err = [(PI ** k + 3 * (3 * PI) ** k) * 36 * DTOT / fact[k] for k in range(K + 1)]


def F_matrix(side, c, rho):
    """(K+1) x J matrix F with  D F(c+x) = sum_k sum_j F[j,k] x^j T_{k+1}'(xi)/w + err,
    and the data bounding err on |x| <= rho: per-order bounds eta_j, and the target remainder."""
    H = H_taylor(c)[side]
    tm = target_taylor(side, c, K) * DCT.transpose()      # (K+1) x J
    Fm = (tm - H) if side == 0 else (H - tm)
    lo = c - rho
    require(lo > 0, "Taylor cell touches 0")
    mb = Mbound(side, c, K)
    eta = [(mb[j] * epsJ + sol_err[j]).upper() for j in range(K + 1)]
    mr = Mbound(side, lo, K + 1, s_hi=c + rho)[K + 1]
    rt = (mr * arb(rho) ** (K + 1) / cauchy_r).upper()      # d/dq of the s-Taylor remainder, by Cauchy in q
    return Fm, eta, rt


_P = {}


def piece_matrix(a, bb):
    """J x J matrix P with T_{k+1}'(xi0 + r u)/w = sum_i P[k,i] u^i  on xi in [a,b]"""
    key = (a, bb)
    if key in _P:
        return _P[key]
    x0, r = arb((a + bb) / 2), arb((bb - a) / 2)
    # polynomials in u: T_n and T_n' by recurrence
    T = [[arb(1)], [x0, r]]
    for n in range(1, J):
        nxt = [arb(0)] * (n + 2)
        for d_, co in enumerate(T[n]):
            nxt[d_] += 2 * x0 * co
            nxt[d_ + 1] += 2 * r * co
        for d_, co in enumerate(T[n - 1]):
            nxt[d_] -= co
        T.append(nxt)
    rows = []
    for k in range(1, J + 1):
        # T_k' = (d/du T_k)/r
        der = [T[k][i + 1] * (i + 1) / r for i in range(len(T[k]) - 1)]
        rows.append([(der[i] if i < len(der) else arb(0)) / arb(w) for i in range(J)])
    P = arb_mat(rows)
    _P[key] = P
    return P


s_star = fmpq(179, 2)
node_low = [n for n in nodes if n <= 88]
RHO = fmpq(1, 8)
XI0 = [(fmpq(-1), fmpq(-1, 2)), (fmpq(-1, 2), fmpq(0)), (fmpq(0), fmpq(1, 2)), (fmpq(1, 2), fmpq(1))]
stats = [dict(node=0, reg=0, minnode=None, minreg=None, taylor=0) for _ in range(2)]


def eval_piece(Fm, eta, rt, side, rho, piece, node):
    C = Fm * piece_matrix(*piece)
    r = arb(rho)
    s = arb(0)
    var_s = arb(0)
    var_q = arb(0)
    p = arb(1)
    if not node:
        for i in range(1, J):
            var_q += abs(C[0, i])
        for i in range(J):
            s += abs(C[0, i]) if i else 0
        err = eta[0]
        for j in range(1, K + 1):
            p *= r
            row = sum((abs(C[j, i]) for i in range(J)), arb(0))
            s += row * p
            var_s += abs(C[j, 0]) * p
            err += eta[j] * p
        err += rt + rem_H(side, rho, 0)
        cen = C[0, 0]
        lb = (cen - s - err).lower()
    else:
        for i in range(1, J):
            var_q += 2 * abs(C[2, i])
            s += 2 * abs(C[2, i])
        err = 2 * eta[2]
        for j in range(3, K + 1):
            p *= r
            row = sum((abs(C[j, i]) for i in range(J)), arb(0))
            s += j * (j - 1) * row * p
            var_s += j * (j - 1) * abs(C[j, 0]) * p
            err += j * (j - 1) * eta[j] * p
        err += rt * (K + 1) * K / r ** 2 + rem_H(side, rho, 2)
        cen = 2 * C[2, 0]
        lb = (cen - s - err).lower()
    return lb, cen, var_s, var_q, err


def check_box(side, lo, hi, node=None):
    """node=None: D F > 0 on [lo,hi];  otherwise [lo,hi] is centred at the node and D F'' > 0 is checked"""
    stack = [(lo, hi, XI0)]
    while stack:
        lo, hi, pieces = stack.pop()
        c, rho = (lo + hi) / 2, (hi - lo) / 2
        if node is None and (rho > RHO or rho > c / 6):
            stack += [(lo, c, pieces), (c, hi, pieces)]
            continue
        Fm, eta, rt = F_matrix(side, c, rho)
        stats[side]["taylor"] += 1
        todo = list(pieces)
        bad_s = []
        while todo:
            piece = todo.pop()
            lb, cen, var_s, var_q, err = eval_piece(Fm, eta, rt, side, rho, piece, node is not None)
            if lb > 0:
                st = stats[side]
                key = "node" if node is not None else "reg"
                st[key] += 1
                mk = "minnode" if node is not None else "minreg"
                if st[mk] is None or lb < st[mk][0]:
                    st[mk] = (lb, c, piece)
                continue
            x = float(c.p) / float(c.q)
            require(not (cen + err < 0), f"side {side+1}: NEGATIVE value at s={x:.6f}, xi in [{piece[0]},{piece[1]}]")
            if cen + err < 0:
                continue
            a, bb = piece
            if var_q > var_s and var_q.upper() >= err.upper():     # search heuristic only: split xi if xi dominates
                require(bb - a > fmpq(1, 2 ** 12), f"side {side+1}: cell not certified near s={x:.6f} (xi): lb={lb.str(3)} cen={cen.str(3)} var_s={var_s.str(3)} var_q={var_q.str(3)} err={err.str(3)} rho={rho} node={node}")
                if bb - a > fmpq(1, 2 ** 12):
                    m_ = (a + bb) / 2
                    todo += [(a, m_), (m_, bb)]
                elif not args.keep_going:
                    break
            else:
                bad_s.append(piece)
        if bad_s:
            require(rho > fmpq(1, 2 ** 14), f"side {side+1}: cell not certified near s={float(c.p)/float(c.q):.6f} (s)")
            if rho > fmpq(1, 2 ** 14):
                if node is None:
                    stack += [(lo, c, bad_s), (c, hi, bad_s)]
                else:                       # shrink the node box; the removed parts become regular boxes
                    nr = rho / 2
                    stack += [(c - nr, c + nr, bad_s)]
                    check_box(side, lo, c - nr)
                    check_box(side, c + nr, hi)


# ---------------------------------------------------------------- origin and tail
NPART = 128                                       # q-subintervals for the two origin estimates
s_parts = [arb(qlo + (qhi - qlo) * fmpq(2 * i + 1, 2 * NPART)) + arb(0, arb((qhi - qlo) / (2 * NPART))) for i in range(NPART)]


def origin_direct():
    sup_H1 = (V_i[0] + 3 * V_i[1]).upper()
    s_a = fmpq(1, 5)
    while True:
        sa = arb(s_a)
        worst = None
        for q in s_parts:
            beta = beta_of(q)
            tau1 = max(tau0.upper(), (beta + 1).exp().upper(), key=lambda t: t)
            tstar = max(tau0.upper(), beta.exp().upper(), key=lambda t: t)
            neg = tstar ** q / q * max((beta - tau0.log()).upper(), arb(0), key=lambda t: t)
            low = ((sa ** (-q) * gam_up(q, tau1 * sa) - neg) / Nq_of(q)).lower()
            worst = low if worst is None or low < worst else worst
        if worst > sup_H1 or s_a < fmpq(1, 4000):
            break
        s_a = s_a * fmpq(3, 4)
    require(worst > sup_H1, "direct side near 0")
    log(f"D F1 > 0 on (0, {s_a}]: target derivative >= {worst.str(5)} > sup|H1| <= {sup_H1.str(5)}")
    return s_a


def origin_dual():
    y1 = fmpq(1, 256)
    r = arb(y1)
    H = H_taylor(0)[1]
    worstH = None
    for k_ in range(32):
        piece = (fmpq(-16 + k_, 16), fmpq(-15 + k_, 16))
        C = H * piece_matrix(*piece)
        low = C[1, 0] - sum((abs(C[1, i]) for i in range(1, J)), arb(0))
        p = arb(1)
        for j in range(2, K + 1):
            p *= r
            low -= j * sum((abs(C[j, i]) for i in range(J)), arb(0)) * p
        low = low.lower()
        worstH = low if worstH is None or low < worstH else worstH
    remd = (9 * PI * V_i[0] * (3 * PI * r) ** K + PI * V_i[1] * (PI * r) ** K) / fact[K] * 2
    H2p = worstH - remd - (PI + 9 * PI) * 36 * DTOT             # |p2'| <= pi V, |(K p1)'| <= 9 pi V
    worst = None
    c1 = kappa ** 2 * r
    for q in s_parts:
        beta = beta_of(q)
        blo = beta.lower()
        top = min(tau0.lower(), blo.exp().lower(), key=lambda t: t)
        bot = (c1 / 4).upper()
        Nsteps = 120
        ratio = (top / bot) ** (arb(1) / Nsteps)
        ta = bot
        Ip = arb(0)
        for i in range(Nsteps):
            tb = (ta * ratio) if i < Nsteps - 1 else top
            pw = min((ta ** (q - 3)).lower(), (tb ** (q - 3)).lower(), key=lambda t: t)
            f1 = max((blo - tb.log()).lower(), arb(0), key=lambda t: t)
            Ip += pw * (-c1 / ta).exp() * f1 * (kappa ** 2 - PI * hh * tb) * (tb - ta)
            ta = tb
        Im = arb(0)
        if not (blo.exp() > tau0):
            lo_t = blo.exp()
            pw = max((lo_t ** (q - 3)).upper(), (tau0 ** (q - 3)).upper(), key=lambda t: t)
            Im = (tau0 - lo_t) * pw * (tau0.log() - blo) * kappa ** 2
        val = (kappa / Nq_of(q) * (Ip - Im)).lower()
        worst = val if worst is None or val < worst else worst
    total = H2p + (worst if worst > 0 else worst * (PI * hh * r).exp())
    log(f"  dual origin: H2 derivative >= {H2p.str(5)}, potential term >= {worst.str(5)}")
    require(total.lower() > 0, f"dual side near 0: {total.str(5)}")
    log(f"D F2' > 0 on [0, 1/256]: lower bound {total.lower().str(5)}")
    return y1


def tail():
    ss = arb(s_star)
    low_idx = [i for i, n in enumerate(N0) if n <= 88]
    high_idx = [i for i, n in enumerate(N0) if n > 88]
    high = DTOT
    for i in range(2):
        for k in range(J):
            cl, dl, _ = lists[i][k]
            high += sum((abs(cl[x]) + abs(dl[x]) for x in high_idx), arb(0)) * tp[k]
    wt = NORM[0] + NORM[1]
    ct = CMAX[0] + CMAX[1]
    direct = PI ** 2 * 36 * high
    transf = (3 * (3 * PI) ** 2 * (36 * wt + 25 * ct) * (-arb("0.70") * ss).exp()
              + arb("1.25") * (arb("1.32") * PI) ** 2 * (arb("2.54") * wt / ss + 2 * ct) * (-arb("0.187") * ss).exp())
    # |d/dq d^2/ds^2 T| for s >= s_star:  Gamma(a,x) <= 2 x^{a-1} e^{-x},  E_{-m}(z) <= 2 e^{-z}/z  (x,z large)
    require(tau0 * ss > 2 * (sig2 + 3) and lamz * ss > 2 * (3 - sig1), "asymptotic range")
    tg = []
    for side in (0, 1):
        tot = arb(0)
        for bb in range(3):
            a_ = 2 - bb
            mult = math.comb(2, bb) * (PI * hh) ** a_
            if side == 0:
                tot += mult * Rsup * 2 * tau0 ** (sig2 + bb - 1) * (-rate1 * ss).exp() / ss
            else:
                tot += mult * Rsup * kappa * tau0 ** (sig2 - 1) * lamz ** bb * 2 * (-rate2 * ss).exp() / (lamz * ss)
        tg.append((tot / cauchy_r).upper())
    weights = [[1 / (ss - N0[x]) ** 2 for x in low_idx], [arb(1) / (ss - N0[x]) for x in low_idx]]
    ncols = len(low_idx)
    for side, sig in ((0, -1), (1, 1)):
        cmat = arb_mat([[lists[side][k][0][x] for k in range(J)] for x in low_idx])
        dmat = arb_mat([[lists[side][k][1][x] for k in range(J)] for x in low_idx])
        worst = None
        stack = [(fmpq(-1) + fmpq(k_, 8), fmpq(-1) + fmpq(k_ + 1, 8)) for k_ in range(16)]
        need = (arb("0.68") ** -1) * (direct + transf + tg[side]) / 2
        while stack:
            a, bb = stack.pop()
            P = piece_matrix(a, bb)
            cc, dd = cmat * P, dmat * P
            Cpart = arb_mat([[arb(ext[k + 1][3 * side + 2]) for k in range(J)]]) * P
            val = sig * Cpart[0, 0] - sum((abs(Cpart[0, i]) for i in range(1, J)), arb(0))
            for x in range(ncols):
                val -= sum((abs(cc[x, i]) for i in range(J)), arb(0)) * weights[0][x]
                val -= sum((abs(dd[x, i]) for i in range(J)), arb(0)) * weights[1][x]
            val = (val - DTOT * fmpq(2, 3)).lower()
            if val > need:
                worst = val if worst is None or val < worst else worst
            elif bb - a > fmpq(1, 2 ** 9):
                m_ = (a + bb) / 2
                stack += [(a, m_), (m_, bb)]
            else:
                require(False, f"tail side {side+1} at xi in [{a},{bb}]: sigma R >= {val.str(5)}, need {need.str(5)}")
                if not args.keep_going:
                    break
        if worst is not None:
            log(f"tail D F{side+1}: sigma D R_low >= {worst.str(5)} > |D Z''|/(2*0.68) <= {need.upper().str(5)}")


# ---------------------------------------------------------------- origin estimates for the interval [1,2]
def rho_parts(n):
    """for each of the n q-subintervals of [1,2]: (q ball, upper end, rho1 ball, rho1' ball) by a Taylor
    polynomial at the dyadic midpoint plus the Cauchy remainder from the disk |q-m| <= cauchy_r"""
    out = []
    half = fmpq(1, 2 * n)
    for i in range(n):
        m = 1 + (2 * i + 1) * half
        old = ctx.cap
        ctx.cap = 4
        s = arb_series([m, 1])
        zd = s.zeta(1, True)
        z1 = s.zeta(arb(1) / 3, True) - s.zeta(arb(2) / 3, True)
        f = (1 + (s - 1) * zd) * (s * (-arb(3).log())).exp() * z1
        a = (1 / (6 * (s + 1).gamma() * f)).coeffs()
        ctx.cap = old
        x = arb(0, arb(half).upper())
        eta = arb(half) / cauchy_r
        rem0 = R1sup * eta ** 4 / (1 - eta)
        rem1 = R1sup / cauchy_r * 4 * eta ** 3 / (1 - eta) ** 2
        rho1 = a[0] + x * (a[1] + x * (a[2] + x * a[3])) + arb(0, rem0.upper())
        drho1 = a[1] + x * (2 * a[2] + x * 3 * a[3]) + arb(0, rem1.upper())
        out.append((arb(m) + x, m + half, rho1, drho1))
    return out


def origin_direct_low():
    """d/dq [s^-q Gamma(q, tau0 s)/N_q] = rho' A + rho int tau^{q-1} e^{-tau s} ln tau >= (rho' + rho ln tau0) A,
    A = s^-q Gamma(q, tau0 s), rho = 1/N_q = (q-1) rho1 >= 0; A decreases in s"""
    sup_H1 = (V_i[0] + 3 * V_i[1]).upper()
    parts = rho_parts(128)
    s_a = fmpq(1, 5)
    while True:
        sa = arb(s_a)
        worst = None
        for q, qend, rho1, drho1 in parts:
            rho = (q - 1) * rho1
            drho = rho1 + (q - 1) * drho1
            c = drho + rho * tau0.log()
            require(c > 0, "rho' + rho ln tau0 > 0")
            low = (c * sa ** (-q) * gam_up(q, tau0 * sa)).lower()
            worst = low if worst is None or low < worst else worst
        if worst > sup_H1 or s_a < fmpq(1, 10 ** 6):
            break
        s_a = s_a * fmpq(3, 4)
    require(worst > sup_H1, "direct side near 0")
    log(f"D F1 > 0 on (0, {s_a}]: target derivative >= {worst.str(5)} > sup|H1| <= {sup_H1.str(5)}")
    return s_a


def origin_dual_low():
    """D F2(y) = [D H2(y) - D H2(0)] + Delta(y),  Delta(y) = d/dq [e^{pi h y} V_q(y) - V_q(0)],
    V_q(0) = kappa tau0^{q-1} rho1(q),  D H2(0) = -d/dq V_q(0) =: c(q) (identity h^(0) = const),
    Delta(y) >= c(q) g(tau*, y),  g(tau,y) = 1 - exp(-y (kappa^2/tau - pi h)),  tau* = min(e^{beta_q}, tau0),
    g concave in y.  Hence D F2(y) >= y [ c g(tau_hi, y1)/y1 - sup (-D H2')^+ ] > 0 on (0, y1]."""
    y1 = fmpq(1, 256)
    r = arb(y1)
    H = H_taylor(0)[1]
    worstH = None
    for k_ in range(32):
        piece = (fmpq(-16 + k_, 16), fmpq(-15 + k_, 16))
        C = H * piece_matrix(*piece)
        low = C[1, 0] - sum((abs(C[1, i]) for i in range(1, J)), arb(0))
        p = arb(1)
        for j in range(2, K + 1):
            p *= r
            low -= j * sum((abs(C[j, i]) for i in range(J)), arb(0)) * p
        low = low.lower()
        worstH = low if worstH is None or low < worstH else worstH
    remd = (9 * PI * V_i[0] * (3 * PI * r) ** K + PI * V_i[1] * (PI * r) ** K) / fact[K] * 2
    H2p = worstH - remd - (PI + 9 * PI) * 36 * DTOT
    Mp = max(-H2p.lower(), arb(0), key=lambda t: t)
    worst = None
    cmin = None
    for q, qend, rho1, drho1 in rho_parts(128):
        c = -kappa * tau0 ** (q - 1) * (tau0.log() * rho1 + drho1)
        require(c > 0, "c(q) = -d V_q(0)/dq > 0")
        beta_hi = (-1 / (arb(qend) - 1) - (drho1 / rho1).lower()).upper()
        tau_hi = min(beta_hi.exp().upper(), tau0.upper(), key=lambda t: t)
        lam = kappa ** 2 / tau_hi - PI * hh
        require(lam > 0, "kernel rate")
        g = 1 - (-lam * r).exp()
        val = (c * g / r - Mp).lower()
        worst = val if worst is None or val < worst else worst
        cmin = c.lower() if cmin is None or c.lower() < cmin else cmin
    require(worst > 0, f"dual side near 0: {worst.str(5)}")
    log(f"  dual origin: H2 derivative >= {H2p.str(5)}, c(q) >= {cmin.str(5)}")
    log(f"D F2(y)/y > 0 on (0, 1/256]: lower bound {worst.str(5)}")
    return y1


# ---------------------------------------------------------------- run
BOXES = []
if args.part in ("all", "rest"):
    tail()
s_a = origin_direct_low() if LOW else origin_direct()
if args.part in ("all", "rest"):
    y1 = origin_dual_low() if LOW else origin_dual()
else:
    y1 = fmpq(1, 256)
for side, start in ((0, s_a), (1, y1)):
    if args.part not in ("all", f"side{side+1}"):
        continue
    prev = start
    t_side = time.time()
    for idx, mm in enumerate(node_low):
        check_box(side, mm - RHO, mm + RHO, node=mm)
        check_box(side, prev, mm - RHO)
        prev = mm + RHO
        if idx % 5 == 4:
            log(f"  side {side+1}: done up to node {mm}; {stats[side]['taylor']} Taylor cells")
    check_box(side, prev, s_star)
    st = stats[side]
    log(f"D F{side+1}: {st['node']} node boxes (min D F'' bound {st['minnode'][0].str(3)}), {st['reg']} regular boxes "
        f"(min bound {st['minreg'][0].str(3)}), {st['taylor']} Taylor cells, {time.time()-t_side:.0f}s")

if FAILS:
    print("VERIFICATION FAILED:", len(FAILS), "failures")
    sys.exit(1)
log(f"ALL CHECKS PASSED ({args.part}) for q in [{qlo}, {qhi}]")
