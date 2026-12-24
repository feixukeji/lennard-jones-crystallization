#!/usr/bin/env python
"""Rigorous verification for all exponents q = n/2 >= 24 (the end q -> infinity).

Usage: python verify_large_exponents.py certificates/large_exponents.json

Limit problem: H_inf = cardinal interpolant with H1(1) = -e^{pi theta}/6, H1'(1) = -pi theta e^{pi theta}/6,
all other node data zero, extra coordinates D (rationals).  For q >= q0 let H_q be the exact interpolant of
q^2 (d/dq of the targets) with extra coordinates D (i.e. d(q) = D/q^2); H_q = H_inf + H_E with H_E small
uniformly in q >= q0.  Proved here, for all q >= q0:
  F1 = e^{pi theta s} q^2 d/dq V_q(s) - H_q1(s) > 0 off the node set,
  F2 = H_q2(y) + e^{pi theta y} q^2 d/dq V^_q(y) > 0 off the nodes and 0,
and h_HR := 6 e^{-pi theta s} H_inf1 <= 0 for s >= 1 - 1/128, h_HR^ >= 0 (sticky-disk certificate).
The interpolation machinery is that of verify_pair.py.  (theta = 2/5 is called h in the code.)
"""
import json, sys, time, argparse
from fractions import Fraction
from flint import arb, acb, arb_mat, acb_mat, arb_series, fmpq, ctx

ctx.prec = 200

ap = argparse.ArgumentParser()
ap.add_argument("cert")
ap.add_argument("--K", type=int, default=24, help="Taylor order in cells")
ap.add_argument("--keep-going", action="store_true")
args = ap.parse_args()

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
q0 = int(cert["q0"])
require(q0 >= 24, "q0 >= 24")
h = Q_(cert["h"])
require(h == fmpq(2, 5), "h = 2/5")
M = int(cert["M"])
Nq = int(cert["Nq"])
require(M >= 100 and Nq >= 100, "M and Nq must be at least 100")
extras = [Q_(x) for x in cert["extras"]]

b = arb(3).sqrt() / 2
BB = fmpq(4, 3)
kappa = 2 * PI / arb(3).sqrt()
tau0 = kappa
hh = arb(h)
pth = PI * hh
rate1 = tau0 - pth
rate2 = kappa ** 2 / tau0 - pth
require(rate1 > 1 and rate2 > 1, "rates")

LSET = [0, 1, 3, 4, 7, 9]
nodes = [n for n in range(1, M + 1) if n % 12 in LSET]
N0 = [0] + nodes
NN = len(nodes)
require(cert["nodes"] == nodes, "node list mismatch")


def read_list(name, i):
    c = [arb(extras[3 * i])] + [arb(float.fromhex(x)) for x in cert[name]["c"]]
    d = [arb(extras[3 * i + 1])] + [arb(float.fromhex(x)) for x in cert[name]["d"]]
    require(len(c) == len(N0) and len(d) == len(N0), "coefficient list length")
    return c, d, arb(extras[3 * i + 2])


lists = [read_list("list1", 0), read_list("list2", 1)]

# ---------------------------------------------------------------- sine product P(s) = sum_l P_l e^{i pi l s/6}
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


for s_ in (arb("0.37"), arb("5.9")):
    v = sum((Pl[l] * (I * PI * l * s_ / 6).exp() for l in range(-6, 7)), acb(0))
    require((v.real - Pprod(s_)).abs_upper() < arb("1e-40") and v.imag.abs_upper() < arb("1e-40"), "sine product coefficients")

# node constants Q_a, D_a and quadratic barrier P(s) >= .68 (s-m)^2 (endpoint values)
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
    require(Qa > arb("0.68"), "barrier at node")
for lo, hi in ((0, 1), (1, 3), (3, 4), (4, 7), (7, 9), (9, 12)):
    mid = fmpq(lo + hi, 2)
    half = fmpq(hi - lo, 2)
    require(Pprod(arb(mid)) / arb(half) ** 2 > arb("0.68"), f"barrier at midpoint of [{lo},{hi}]")


# ---------------------------------------------------------------- kernel and its bounds (h = 2/5)
def lam_of(t):
    return I / (b * (t + I * hh))


def z_of(t):
    return -arb(BB) / (t + I * hh) - I * hh


def qfun(t):
    return PI * z_of(t).imag


require(abs(lam_of(arb(0))) < 3 and abs(z_of(arb(0))) < 3, "lambda,z at 0")
require(qfun(arb(1)) > arb("0.187") and qfun(arb(fmpq(5, 6))) > arb("0.70"), "damping exponents")
require(abs(lam_of(arb(fmpq(5, 6)))) < arb("1.25") and abs(z_of(arb(fmpq(5, 6)))) < arb("1.32"), "last interval bounds")
require(2 * PI * hh * arb(BB) / (1 + hh ** 2) ** 2 > arb("2.48"), "slope of damping at t=1")
Qmin = arb("1.75")
Dmax = arb("2.12")
require(3 * (1 + Dmax + 3 * PI) / Qmin < 22, "prefactor 22")
require(arb("1.25") * (1 + Dmax + arb("1.32") * PI) / Qmin < arb("5.3"), "prefactor 5.3")
require(22 * 36 / (arb("0.187").exp() - 1) < 4000, "norm of S < 4000")
require(PI ** 2 * arb(fmpq(65, 18)) < 36 and 2 * PI * arb(fmpq(16, 3)) < 36, "variation constant 36")
absPl = [abs(Pl[l]) for l in range(0, 7)]
require((sum((absPl[l] * arb(fmpq(l, 6)) ** 2 for l in range(1, 7)), arb(0)) - arb(fmpq(65, 18))).abs_upper() < arb("1e-40"), "moment 65/18")
require((sum((absPl[l] * arb(fmpq(l, 6)) for l in range(1, 7)), arb(0)) - arb(fmpq(16, 3))).abs_upper() < arb("1e-40"), "moment 16/3")
require((absPl[0] + 2 * sum(absPl[1:], arb(0)) - 25).abs_upper() < arb("1e-40"), "atom variation 25")
# disk |t-u| <= 1/6 used for the quadrature error
require(1 / (b * (hh - arb(1) / 6)) < 5 and arb(BB) / (hh - arb(1) / 6) + hh < arb("6.2"), "disk bounds lambda,z")
for j in range(1, 7):
    u = arb(fmpq(2 * j - 1, 12))
    require(arb(BB) * (hh - arb(1) / 6) / (u * u + hh * hh - arb(1) / 36) - hh > arb("-0.081"), "disk bound Im z")

# ---------------------------------------------------------------- quadrature
gl = [arb.legendre_p_root(Nq, k, weight=True) for k in range(Nq)]
TQ, WQ, JQ = [], [], []
for j in range(1, 7):
    u = arb(fmpq(2 * j - 1, 12))
    for x, w in gl:
        TQ.append(u + x / 12)
        WQ.append(w / 12)
        JQ.append(j)
NQ = len(TQ)
TP = TQ + [arb(fmpq(j, 6)) for j in range(7)]       # all spectral points (quadrature + atoms)
NT = len(TP)
DQ = 2 * Nq - 1                                     # degree of exactness
quad_base = arb(1) / 3 / arb(2) ** DQ               # error <= (1/3) 2^-DQ * sup over the six disks (summed)
log(f"Gauss-Legendre nodes done; {NQ} points + 7 atoms")

# alpha_{j,n} = sum_{l>=j} P_l e^{i pi t_l n},  beta = same with t_l
alpha, beta = {}, {}
for j in range(1, 7):
    for n in N0:
        sa, sb = acb(0), acb(0)
        for l in range(j, 7):
            v = Pl[l] * (I * PI * fmpq(l * n, 6)).exp()
            sa += v
            sb += v * fmpq(l, 6)
        alpha[j, n], beta[j, n] = sa, sb
phase = []                                           # e^{-i pi t_q n}
for q in range(NQ):
    phase.append([(-I * PI * TQ[q] * n).exp() for n in N0])
log("phases done")


def masses(cl, dl, C):
    out = [None] * NT
    for j in range(1, 7):
        qs = range((j - 1) * Nq, j * Nq)
        X = [[-PI * cl[i] * beta[j, n] + I * dl[i] * alpha[j, n], PI * cl[i] * alpha[j, n]] for i, n in enumerate(N0)]
        Ph = acb_mat([phase[q] for q in qs])
        R = Ph * acb_mat(X)
        for r_, q in enumerate(qs):
            out[q] = 2 * PI * WQ[q] * (R[r_, 0] + TQ[q] * R[r_, 1])
    for j in range(7):
        out[NQ + j] = (1 if j == 0 else 2) * Pl[j] * C
    return out


MU = [masses(*lists[0]), masses(*lists[1])]
log("spectral masses of the two reference lists done")


def disk_bound(cl, dl):
    """sup over |t-u_j|<=1/6 of |density| , for j=1..6"""
    out = []
    ex = [(PI * n / 6).exp() for n in N0]
    for j in range(1, 7):
        u = fmpq(2 * j - 1, 12)
        sc = sum((abs(cl[i]) * ex[i] for i in range(len(N0))), arb(0))
        sd = sum((abs(dl[i]) * ex[i] for i in range(len(N0))), arb(0))
        fc = sum((abs(Pl[l]) * arb(fmpq(l, 6) - u + fmpq(1, 6)) for l in range(j, 7)), arb(0))
        fd = sum((abs(Pl[l]) for l in range(j, 7)), arb(0))
        out.append(2 * PI * (PI * fc * sc + fd * sd))
    return out


BD = [sum(disk_bound(l[0], l[1]), arb(0)) for l in lists]
norms = [sum((abs(x) for x in l[0]), arb(0)) + sum((abs(x) for x in l[1]), arb(0)) for l in lists]   # without C
Cabs = [abs(l[2]) for l in lists]
log("reference l1 norms (without constant):", norms[0].str(8), norms[1].str(8), " constants:", Cabs[0].str(5), Cabs[1].str(5))

# Taylor matrices
K = args.K
LAM = [lam_of(t) for t in TP]
ZZ = [z_of(t) for t in TP]


def taylor_matrix(vals, lead):
    rows = []
    cur = list(lead)
    for k in range(K + 1):
        rows.append(cur)
        cur = [cur[q] * vals[q] / (k + 1) for q in range(NT)]
    return acb_mat(rows)


AM = taylor_matrix([I * PI * t for t in TP], [acb(1)] * NT)
BM = taylor_matrix([I * PI * z for z in ZZ], LAM)
fact = [arb(1)]
for k in range(1, K + 8):
    fact.append(fact[-1] * k)

DELTA = None          # l1 bound for (exact lists) - (reference lists); set after the correction estimate


def H_taylor(c, errors=True):
    """Taylor coefficients at c (exact rational >= 0) of H1, H2 (reference lists), with balls widened by the
    quadrature error and, if errors, by the correction to the exact lists."""
    ca = arb(c)
    e1 = [(I * PI * t * ca).exp() for t in TP]
    e2 = [(I * PI * z * ca).exp() for z in ZZ]
    va = acb_mat([[MU[0][q] * e1[q], MU[1][q] * e1[q]] for q in range(NT)])
    vb = acb_mat([[MU[1][q] * e2[q], MU[0][q] * e2[q]] for q in range(NT)])
    A1 = AM * va
    B1 = BM * vb
    out = [[], []]
    ea, eb = (PI * ca / 6).exp(), (arb("0.081") * PI * ca).exp()
    for k in range(K + 1):
        pa = (PI * arb(fmpq(13, 12))) ** k / fact[k]
        pb = 5 * (arb("6.2") * PI) ** k / fact[k]
        trunc = (PI ** k + 3 * (3 * PI) ** k) * 36 * DELTA / fact[k] if errors else arb(0)
        for i in range(2):
            err = quad_base * (pa * ea * BD[i] + pb * eb * BD[1 - i]) + trunc
            out[i].append(A1[k, i].real + B1[k, i].real + arb(0, err.abs_upper()))
    return out


# ---------------------------------------------------------------- finite block  D = - J K  (positive nodes <= M)
W_rows = []
for q in range(NQ):
    j = JQ[q]
    row = []
    for i, n in enumerate(nodes):
        row.append(2 * PI * WQ[q] * phase[q][i + 1] * (-PI * beta[j, n] + TQ[q] * PI * alpha[j, n]))
    for i, n in enumerate(nodes):
        row.append(2 * PI * WQ[q] * phase[q][i + 1] * I * alpha[j, n])
    W_rows.append(row)
KV = []
for mm in nodes:
    KV.append([LAM[q] * (I * PI * ZZ[q] * mm).exp() for q in range(NQ)])
KD = [[KV[r][q] * I * PI * ZZ[q] for q in range(NQ)] for r in range(NN)]
Wm = acb_mat(W_rows)
log("finite-block mass matrix built")
KWv = acb_mat(KV) * Wm
KWd = acb_mat(KD) * Wm
log("finite-block products done")
Dm = arb_mat(2 * NN, 2 * NN)
ex_n = [(PI * n / 6).exp() for n in nodes]
for r, mm in enumerate(nodes):
    Qa, Da = QD[mm % 12]
    em = (arb("0.081") * PI * mm).exp()
    for col in range(2 * NN):
        err = quad_base * 6 * 5 * 220 * ex_n[col % NN] * em
        v = KWv[r, col].real + arb(0, err.abs_upper())
        dv = KWd[r, col].real + arb(0, (err * arb("6.2") * PI).abs_upper())
        Dm[r, col] = -v / Qa
        Dm[NN + r, col] = -(dv - Da * v) / Qa
del W_rows, Wm, KWv, KWd, KV, KD
Id = arb_mat(2 * NN, 2 * NN)
for i in range(2 * NN):
    Id[i, i] = 1


def col_norm(Mx):
    n = Mx.nrows()
    best = arb(0)
    for c in range(Mx.ncols()):
        s = sum((abs(Mx[r, c]) for r in range(n)), arb(0))
        s = s.upper()
        if s > best:
            best = s
    return best


Rp = (Id - Dm).inv()
Rm = (Id + Dm).inv()
NORM_INV = (col_norm(Rp) + col_norm(Rm)).upper()
require(NORM_INV.is_finite() and NORM_INV < 1000, "finite block inverse")
log("||L_FF^-1||_1 <=", NORM_INV.str(10))


# ---------------------------------------------------------------- residual and correction
def Upsilon(r, w, c):
    return (800 * (w + c) * (-arb("0.70") * r).exp() / (1 - (-arb("0.70")).exp())
            + arb("5.3") * (arb("2.54") * w / r + 2 * c) * (-arb("0.187") * r).exp() / (1 - (-arb("0.187")).exp()))


# ---------------------------------------------------------------- bounds uniform in q >= q0
import math as _math
while len(fact) < 80:
    fact.append(fact[-1] * len(fact))
Q0 = arb(q0)
LOG3 = arb(3).log()


def lattice_excess():
    """dZ >= (Z(2q) - 6) 3^q  and  dZp >= (sum r(n) n^-q ln n) 3^q  for all q >= q0 (decreasing in q)"""
    mult = {}
    for j in range(-25, 26):
        for k in range(-25, 26):
            n = j * j + j * k + k * k
            if 1 < n <= 400:
                mult[n] = mult.get(n, 0) + 1
    s0, s1 = arb(0), arb(0)
    for n, m_ in mult.items():
        t = (arb(3) / n) ** q0
        s0 += m_ * t
        s1 += m_ * t * arb(n).log()
    eps = arb("1e-20")
    return (s0 + eps).upper(), (s1 + eps).upper()


sZ, sZp = lattice_excess()
require(sZ < arb("6.1") and sZp / 6 < arb("1.2"), "lattice excess bounds")
dZ = (arb("6.1") * arb(3) ** (-q0)).upper()          # Z(2q) - 6 <= dZ
Z1 = (arb("1.2") * arb(3) ** (-q0)).upper()          # |d/dq ln Z(2q)| <= Z1
PSI = Q0.digamma()
sPSI1 = arb(2).zeta(Q0).sqrt()                       # sqrt(psi'(q0)) = sqrt(zeta(2, q0))
require(PSI > tau0.log() + 1, "psi(q0) > ln tau0 + 1")
require((arb(1) + arb(1) / (q0 * (PSI - tau0.log()))) * tau0 / q0 < arb("0.5"), "monotonicity in q of the bounds")


def rising(j):
    out = arb(1)
    for i in range(j):
        out *= q0 + i
    return out


def Mabs(j, s):
    """bound for q^2 (1/Gamma(q)) int_{tau0}^inf tau^{q+j-1} e^{-tau s} |ln tau - d/dq ln(Gamma(q) q Z(2q))| dtau/(qZ),
    all q >= q0, s >= 2"""
    require(s >= 2, "s >= 2 in the far bound")
    return (q0 * rising(j) * arb(s) ** (-q0 - j) * (arb(s).log() + sPSI1 + arb(j + 1) / q0 + Z1) / 6).upper()


def Ndual(j):
    """same for the dual side: |d^j/dy^j q^2 d/dq V^_q(y)| e^{pi h y} <= e^{-(kappa - pi h) y} * (Leibniz sum of Ndual)"""
    p = q0 - 1 - j
    c = PSI + arb(1) / q0 + Z1
    return (q0 * kappa ** (1 + 2 * j) * tau0 ** (q0 - 1 - j) * (c - tau0.log() + arb(1) / p) / (6 * Q0.gamma() * p)).upper()


def leib(vals, j):
    return sum((arb(_math.comb(j, i)) * pth ** (j - i) * vals[i] for i in range(j + 1)), arb(0)).upper()


s_sw = fmpq(5, 2)
EPS_T = [(leib([Mabs(i, s_sw) for i in range(3)], j) * (pth * arb(s_sw)).exp()).upper() for j in range(3)]
EPS_D = [leib([Ndual(i) for i in range(3)], j) for j in range(3)]
log("uniform target bounds (s >= 5/2): " + ", ".join(x.str(3) for x in EPS_T) + "   dual: " + ", ".join(x.str(3) for x in EPS_D))

# R_q = q^2 d/dq V_q - phi_q on the node cell |s-1| <= rho0
rho0 = fmpq(1, 128)
smin = arb(1 - rho0)
GE = [(tau0 ** (q0 + j) / (Q0.gamma() * (q0 + j))).upper() for j in range(3)]
GQ = [(tau0 ** (q0 + j) / Q0.gamma() * ((PSI - tau0.log()) / (q0 + j) + arb(1) / (q0 + j) ** 2)).upper() for j in range(3)]
ea = (q0 * dZ / 36).upper()                          # q^2 |A - 1/(6q)|
eap = (dZ / 36 + q0 * Z1 / 6).upper()                # q^2 |d/dq (A - 1/(6q))|


def Rbound(j, at_one=False):
    lo = arb(1) if at_one else smin
    lnm = arb(0) if at_one else (-smin.log()).upper()
    pw = rising(j) * lo ** (-q0 - j)
    if j == 0:
        dl = lo ** (-q0) * lnm
    elif j == 1:
        dl = lo ** (-q0 - 1) * (1 + q0 * lnm)
    else:
        dl = lo ** (-q0 - 2) * (q0 * (q0 + 1) * lnm + 2 * q0 + 1)
    return (GE[j] / 6 + eap * (pw + GE[j]) + q0 * GQ[j] / 6 + ea * (dl + GQ[j])).upper()


emax = (pth * arb(1 + rho0)).exp()
R2cell = (emax * (pth ** 2 * Rbound(0) + 2 * pth * Rbound(1) + Rbound(2))).upper()
log(f"node cell at 1: |(e^(pi h s) R_q)''| <= {R2cell.str(3)}")

# ---------------------------------------------------------------- residual of the limit problem and error data
t0v = -(pth.exp()) / 6
t1v = -pth * pth.exp() / 6
resF = arb(0)
for mm in nodes:
    H = H_taylor(mm, errors=False)
    Qa, Da = QD[mm % 12]
    for i in range(2):
        a0, a1 = (t0v, t1v) if (i == 0 and mm == 1) else (arb(0), arb(0))
        resF += abs((a0 - H[i][0]) / Qa) + abs((a1 - H[i][1] - Da * (a0 - H[i][0])) / Qa)
resF = resF.upper()

lamF = arb("0.4")
require(pth - lamF * tau0 < arb("-0.19") and 1 - lamF > arb("0.59"), "far-node exponent")


def jet_err(value, deriv, D):
    return value / Qmin + (deriv + D * value) / Qmin


Qmin, Dmax = arb("1.75"), arb("2.12")
rF_E = arb(0)
for mm in nodes:
    if mm == 1:
        v = pth.exp() * Rbound(0, at_one=True)
        dv = pth.exp() * (pth * Rbound(0, at_one=True) + Rbound(1, at_one=True))
    elif mm <= 8:
        v = (pth * mm).exp() * Mabs(0, mm)
        dv = (pth * mm).exp() * (pth * Mabs(0, mm) + Mabs(1, mm))
    else:
        s_ = (1 - lamF) * mm
        v = ((pth - lamF * tau0) * mm).exp() * Mabs(0, s_)
        dv = ((pth - lamF * tau0) * mm).exp() * (pth * Mabs(0, s_) + Mabs(1, s_))
    rF_E += jet_err(v, dv, Dmax)
    w_ = (-rate2 * mm).exp()                          # dual data
    rF_E += jet_err(w_ * Ndual(0), w_ * (pth * Ndual(0) + Ndual(1)), Dmax)
rF_E = rF_E.upper()
s_ = (1 - lamF) * (M + 1)
rT_E = (jet_err(Mabs(0, s_), pth * Mabs(0, s_) + Mabs(1, s_), Dmax) * (arb("-0.19") * (M + 1)).exp() / (1 - arb("-0.19").exp())
        + jet_err(Ndual(0), pth * Ndual(0) + Ndual(1), Dmax) * (-rate2 * (M + 1)).exp() / (1 - (-rate2).exp())).upper()

Cabs_all = Cabs[0] + Cabs[1]
W_all = norms[0] + norms[1]
dlt = Upsilon(M + 1, arb(1), arb(0)).upper()
S_FT = arb(4000)
denom = 1 - dlt - dlt * NORM_INV * S_FT
require(denom > arb("0.5"), "Schur complement not small")


def solve_bound(rF, rT):
    uT = ((rT + dlt * NORM_INV * rF) / denom).upper()
    uF = (NORM_INV * (rF + S_FT * uT)).upper()
    return (uF + uT).upper()


D0 = solve_bound(resF, Upsilon(M + 1, W_all, Cabs_all).upper())
DE = solve_bound(rF_E, rT_E)
DELTA = (D0 + DE).upper()
log(f"residual {resF.str(3)};  l1 error: reference lists {D0.str(3)}, q-dependence {DE.str(3)}, total {DELTA.str(3)}")
require(DELTA < arb("1e-4"), "correction too large")

H = H_taylor(0, errors=False)
chk1, chk2 = H[0][0] - 1, H[1][0]
log(f"consistency: h_inf(0) - 1 = {chk1.str(4)},  h_inf^(0) = {chk2.str(4)}")
require(chk1.abs_upper() < arb("1e-6") and chk2.abs_upper() < arb("1e-6"), "identities h(0)=1, h^(0)=0")

w_tot = W_all + DELTA
V_i = [36 * (norms[i] + DELTA) + 25 * Cabs[i] for i in range(2)]


def rem_H(i, rho, der):
    r = arb(rho)
    n0_ = K + 1 - der
    f = (PI ** der * (PI * r) ** n0_ * V_i[i] + 3 * (3 * PI) ** der * (3 * PI * r) ** n0_ * V_i[1 - i]) / fact[n0_]
    q = 3 * PI * r / (n0_ + 1)
    require(q < arb("0.5"), "remainder ratio")
    return (f / (1 - q)).upper()


# ---------------------------------------------------------------- targets
c_low = 1 - arb("1e-9")
# 6 Q(q, tau0 s)/Z(2q) >= c_low for s <= 1, q >= q0:  Q = 1 - P, P(q,x) <= x^q/Gamma(q+1)
require(6 * (1 - tau0 ** q0 / (Q0 + 1).gamma()) / (6 + dZ) > c_low, "c_low")


def T_series(s0, order, c):
    """series of e^{pi h s} (c (1 - (1+u) e^{-u}) - (2 - c)) / 6,  u = q0 ln s"""
    old = ctx.cap
    ctx.cap = order + 1
    s = arb_series([s0, 1])
    u = q0 * s.log()
    f = (s * pth).exp() * (c * (1 - (1 + u) * (-u).exp()) - (2 - c)) / 6
    co = f.coeffs()
    ctx.cap = old
    return [co[k] if k < len(co) else arb(0) for k in range(order + 1)]


def T_taylor(c, rho, cc):
    t = T_series(arb(c), K, cc)
    cell = arb(c) + arb(0, arb(rho).upper())
    require(cell > 0, "target cell touches 0")
    rem = (abs(T_series(cell, K + 1, cc)[K + 1]) * arb(rho) ** (K + 1)).upper()
    return t, rem


def F_taylor(side, c, rho, mode):
    """mode: 'low' (s<1, factor c_low), 'G' (exact lower bound), 'zero' (s >= 5/2 resp. dual side)"""
    H = H_taylor(c)[side]
    if side == 1:
        return [H[k] for k in range(K + 1)], arb(0)
    if mode == "zero":
        return [-H[k] for k in range(K + 1)], arb(0)
    t, rt = T_taylor(c, rho, c_low if mode == "low" else arb(1))
    return [t[k] - H[k] for k in range(K + 1)], rt


def lower_value(f, rt, side, rho):
    r = arb(rho)
    s, p = arb(0), arb(1)
    for k in range(1, K + 1):
        p *= r
        s += abs(f[k]) * p
    return (f[0] - s - rt - rem_H(side, rho, 0)).lower()


def lower_second(f, rt, side, rho):
    r = arb(rho)
    s, p = arb(0), arb(1)
    for k in range(3, K + 1):
        p *= r
        s += k * (k - 1) * abs(f[k]) * p
    return (2 * f[2] - s - rt * (K + 1) * K / r ** 2 - rem_H(side, rho, 2)).lower()


stats = [dict(node=0, reg=0, minnode=None, minreg=None) for _ in range(2)]


def note_(side, kind, lb, c):
    st = stats[side]
    st[kind] += 1
    k = "minnode" if kind == "node" else "minreg"
    if st[k] is None or lb < st[k][0]:
        st[k] = (lb, c)


def check_regular(side, lo, hi, mode, extra):
    stack = [(lo, hi)]
    while stack:
        lo, hi = stack.pop()
        c, rho = (lo + hi) / 2, (hi - lo) / 2
        if rho > fmpq(1, 8) or rho > c / (16 if (side == 0 and c < s_sw) else 6):
            stack += [(lo, c), (c, hi)]
            continue
        f, rt = F_taylor(side, c, rho, mode)
        lb = lower_value(f, rt, side, rho) - extra
        if lb > 0:
            note_(side, "reg", lb, c)
            continue
        x = float(c.p) / float(c.q)
        require(not (f[0] + extra < 0), f"side {side+1}: NEGATIVE value at {x:.6f}")
        require(rho > fmpq(1, 2 ** 16), f"side {side+1}: cell not certified near {x:.6f}")
        if f[0] + extra < 0 or rho <= fmpq(1, 2 ** 16):
            if not args.keep_going:
                break
            continue
        stack += [(lo, c), (c, hi)]


def check_node(side, mm, rho, mode, extra, depth=0):
    """D F'' > 0 on |s - mm| <= rho (D F has a double zero at mm); extra = bound of the second derivative of the
    part not in the Taylor model.  Halves rho if needed; returns the rho used"""
    f, rt = F_taylor(side, mm, rho, mode)
    lb = lower_second(f, rt, side, rho) - extra
    if lb > 0:
        note_(side, "node", lb, mm)
        return rho
    require(depth < 3, f"side {side+1}: second derivative not certified near node {mm}")
    if depth >= 3:
        return rho
    return check_node(side, mm, rho / 2, mode, extra, depth + 1)


# ---------------------------------------------------------------- side 1
sup_H = (V_i[0] + 3 * V_i[1]).upper()
s_a = fmpq(7, 8)
while True:
    u_ = q0 * arb(s_a).log()
    val = (c_low * (1 - (1 + u_) * (-u_).exp()) - (2 - c_low)) / 6
    if val > sup_H or s_a < fmpq(1, 4):
        break
    s_a -= fmpq(1, 64)
require(val > sup_H, "direct side near 0")
log(f"F1 > 0 on (0, {s_a}]: target >= {val.lower().str(5)} > sup|H1| <= {sup_H.str(5)}")
check_regular(0, s_a, 1 - rho0, "low", arb(0))
check_node(0, fmpq(1), rho0, "G", R2cell)
# H_inf1 < 0 around s = 1 (needed for the sticky-disk statement)
f1_, rt1_ = F_taylor(0, fmpq(1), rho0, "zero")
require(lower_value(f1_, rt1_, 0, rho0) > 0, "H1 < 0 near s=1")
check_regular(0, 1 + rho0, s_sw, "G", arb(0))
s_star = fmpq(179, 2)
node_low = [n for n in nodes if 1 < n <= 88]
prev = s_sw
for mm in node_low:
    rho = check_node(0, fmpq(mm), fmpq(1, 8), "zero", EPS_T[2])
    check_regular(0, prev, mm - rho, "zero", EPS_T[0])
    prev = mm + rho
check_regular(0, prev, s_star, "zero", EPS_T[0])

# ---------------------------------------------------------------- side 2
y1 = fmpq(1, 256)
r = arb(y1)
H = H_taylor(0)[1]
s_ = arb(0)
for k in range(2, K + 1):
    s_ += k * abs(H[k]) * r ** (k - 1)
remd = (9 * PI * V_i[0] * (3 * PI * r) ** K + PI * V_i[1] * (PI * r) ** K) / fact[K] * 2
F2p = H[1] - s_ - remd - EPS_D[1]
require(F2p.lower() > 0, f"dual side near 0 ({F2p.str(5)})")
log(f"F2' > 0 on [0, 1/256]: lower bound {F2p.lower().str(5)}")
prev = y1
for mm in [n for n in nodes if n <= 88]:
    rho = check_node(1, fmpq(mm), fmpq(1, 8), "zero", EPS_D[2])
    check_regular(1, prev, mm - rho, "zero", EPS_D[0])
    prev = mm + rho
check_regular(1, prev, s_star, "zero", EPS_D[0])
for side in (0, 1):
    st = stats[side]
    log(f"F{side+1}: {st['node']} node cells (min F'' bound {st['minnode'][0].str(4)} at node {st['minnode'][1]}), "
        f"{st['reg']} regular cells (min bound {st['minreg'][0].str(4)})")

# ---------------------------------------------------------------- tail s >= s_star
ss = arb(s_star)
low_idx = [i for i, n in enumerate(N0) if n <= 88]
high_idx = [i for i, n in enumerate(N0) if n > 88]
high = DELTA
for l in lists:
    high += sum((abs(l[0][i]) + abs(l[1][i]) for i in high_idx), arb(0))
direct = PI ** 2 * 36 * high
transf = (3 * (3 * PI) ** 2 * (36 * w_tot + 25 * Cabs_all) * (-arb("0.70") * ss).exp()
          + arb("1.25") * (arb("1.32") * PI) ** 2 * (arb("2.54") * w_tot / ss + 2 * Cabs_all) * (-arb("0.187") * ss).exp())
for i, sig in ((0, -1), (1, 1)):
    c_, d_, C = lists[i]
    Rmin = sig * C - sum((abs(c_[k]) / (ss - N0[k]) ** 2 + abs(d_[k]) / (ss - N0[k]) for k in low_idx), arb(0)) - DELTA * fmpq(2, 3)
    Z2 = direct + transf + (EPS_T[2] if i == 0 else EPS_D[2])
    require(arb("0.68") * Rmin > Z2 / 2, f"tail side {i+1}")
    log(f"tail F{i+1}: sigma R_low >= {Rmin.lower().str(5)},  |Z''| <= {Z2.upper().str(5)}")

if FAILS:
    print("VERIFICATION FAILED:", len(FAILS), "failures")
    sys.exit(1)
log(f"ALL CHECKS PASSED (q -> infinity, q >= {q0})")
