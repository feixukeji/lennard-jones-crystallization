#!/usr/bin/env python
"""Ball arithmetic verification of the explicit constants for the Lennard-Jones potential in the local
crystallization theorem (inputs (N1)-(N4) of the paper and the counting inequalities).

Usage: python verify_local_constants.py

It first executes verify_pair.py on certificates/lennard_jones.json (which proves the auxiliary function)
and reuses its Taylor models of F1 = e^{pi theta s}(V-h)(a sqrt s), which already contain all error balls.
"""
import os, sys, time
from flint import arb, fmpq, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv
PAIR = os.path.join(HERE, "verify_pair.py")
sys.argv = [PAIR, os.path.join(HERE, "certificates", "lennard_jones.json")]
ns = {"__name__": "pair_part"}
exec(compile(open(PAIR).read(), PAIR, "exec"), ns)
sys.argv = argv

T0 = time.time()
PI, F_taylor, lower_value, lower_second = ns["PI"], ns["F_taylor"], ns["lower_value"], ns["lower_second"]
a, e = ns["a_lat"], ns["e_tri"]
theta = arb(2) / 5


def log(*x):
    print(f"[constants {time.time()-T0:6.1f}s]", *x, flush=True)


def req(cond, msg):
    if not cond:
        log("FAIL:", msg)
        print("LOCAL CONSTANTS VERIFICATION FAILED")
        sys.exit(1)


def damp(s):
    return (-PI * theta * arb(s)).exp()


def lo_(x):
    return x.lower()


def fl(q):
    return float(int(q.p)) / float(int(q.q))


t = fmpq(1, 50)                      # tau_0 : tolerance for the shells s = 1, 3
sg = fmpq(1, 16)                     # sigma   : nothing else below s = 4 - sigma
NR = fmpq(1, 32)                     # half-width of the node cells used here

# ------------------------------------------------ 1. node cells: F1'' >= c_m on [m-1/32, m+1/32]
cm = {}
for m in (1, 3):
    f, rt = F_taylor(0, fmpq(m), NR)
    cm[m] = lower_second(f, rt, 0, NR)
    req(cm[m] > 0, f"F1'' at node {m}")
    log(f"F1'' >= {cm[m].str(8)} on [{m}-1/32, {m}+1/32]")

# ------------------------------------------------ 2. eta: lower bound of w = V-h on (0,4-sigma] away from shells 1,3
eta_parts = {}
# origin (0, 1/5]
req(ns["s_a"] == fmpq(1, 5), "origin interval of verify_pair.py changed")
eta_parts["origin"] = lo_(damp(fmpq(1, 5)) * (ns["T1_low"] - ns["sup_H1"]))
# node cells outside |s-m| < t :  w >= e^{-pi theta (m+t)} (c_m/2) t^2
req(t < NR, "tau0 inside node cell")
for m in (1, 3):
    eta_parts[f"node{m}"] = lo_(damp(m + t) * cm[m] / 2 * arb(t) ** 2)
# regular intervals
best = None
ncell = 0
for lo, hi in ((fmpq(1, 5), 1 - NR), (1 + NR, 3 - NR), (3 + NR, 4 - sg)):
    stack = [(lo, hi)]
    while stack:
        x, y = stack.pop()
        c, rho = (x + y) / 2, (y - x) / 2
        if rho > fmpq(1, 64):
            stack += [(x, c), (c, y)]
            continue
        f, rt = F_taylor(0, c, rho)
        lb = lower_value(f, rt, 0, rho)
        if not lb > 0:
            req(rho > fmpq(1, 2 ** 12), "regular cell not certified")
            stack += [(x, c), (c, y)]
            continue
        v = lo_(damp(y) * lb)
        ncell += 1
        if best is None or v < best[0]:
            best = (v, c)
eta_parts["regular"] = best[0]
log(f"{ncell} regular cells; min of w over them >= {best[0].str(6)} (near s={fl(best[1]):.4f})")
for k, v in eta_parts.items():
    log(f"   eta part {k:8s}: {v.str(6)}")
eta = None
for v in eta_parts.values():
    if eta is None or v < eta:
        eta = v
req(eta > 0, "eta")
kappa1 = lo_(damp(1 + t) * cm[1] / 2)
log(f"eta = {eta.str(8)} :  w(a sqrt s) >= eta  on (0, 4-1/16] minus |s-1|<1/50, |s-3|<1/50")
log(f"kappa1 = {kappa1.str(8)} :  w(a sqrt s) >= kappa1 (s-1)^2  for |s-1| <= 1/50")
req(eta > arb("3.497e-6") and kappa1 > arb("4.70"), "quoted eta, kappa1")
req(cm[1] > arb("33.9") and cm[3] > arb("0.777"), "quoted c_1, c_3")

# ------------------------------------------------ 3. counting inequalities
at = arb(t)
asg = arb(sg)
rho = a * (1 - at).sqrt()
cos1 = (1 + 3 * at) / (2 * (1 + at))           # largest cosine between two points of the first shell
th1 = cos1.acos()
req(7 * th1 > 2 * PI, "at most six points in the first shell")
thmax = 2 * PI - 5 * th1
s_cons = 2 * (1 + at) - 2 * (1 - at) * thmax.cos()
req(thmax.cos() > 0 and s_cons < 3 - at and s_cons > 0, "six first-shell points: consecutive distances below the second shell")
log(f"first shell: angle >= {(th1*180/PI).str(6)} deg; if six, angle <= {(thmax*180/PI).str(6)} deg, consecutive s <= {s_cons.str(6)}")
cos3 = (5 + 3 * at) / (6 + 2 * at)
req(11 * cos3.acos() > 2 * PI, "at most ten points in shell 3")


def Vs(s):                                       # V(a sqrt s)
    return a ** -12 * arb(s) ** -6 - 2 * a ** -6 * arb(s) ** -3


req(a * a * (3 - at) > 1, "V increasing on shell 3")
v3 = abs(Vs(3 - at))


def Mpack(r):
    return 4 / (rho ** 2 * (r - rho / 2) ** 4)


M2 = Mpack(a * (3 - at).sqrt())
M3 = Mpack(a * (4 - asg).sqrt())
margin = -2 * e - (5 + 10 * v3 + M3)
log(f"|V(a sqrt(3-t))| = {v3.str(8)}, M2 = {M2.str(8)}, M3 = {M3.str(8)}")
log(f"margin 2|e| - (5 + 10 v3 + M3) = {margin.str(8)}")
req(v3 < arb("0.078572") and M3 < arb("0.8802") and M2 < arb("1.884") and margin > arb("0.098"), "quoted v3, M3, M2, margin")
g, bB = arb(fmpq(3, 50)), arb(fmpq(3, 100))
req(margin - eta - bB > g, "G lower bound")
req(M2 / bB < 63, "M2/b < 63")

# ------------------------------------------------ 4. Lambda = sup sum |h| over rho-separated sets
h0 = -2 * e
Hs = ns["sup_H1"]


def h_abs_bound(r):
    u = r ** -12 + 2 * r ** -6 + Hs * (-PI * theta * (r / a) ** 2).exp()
    return h0 if not u < h0 else u


K0 = 30
Lam = h0
for k in range(1, K0 + 1):
    Lam += (16 * k + 8) * h_abs_bound(k * rho)
req((K0 * rho) > 1, "tail start")
tail_alg = 72 / rho ** 6 / (4 * arb(K0) ** 4)
term = 24 * (K0 + 1) * Hs * (-PI * theta * (1 - at) * (K0 + 1) ** 2).exp()
tail = tail_alg + 2 * term
Lam = (Lam + tail).upper()
req(Lam < arb("441.8"), "quoted Lambda")
log(f"Lambda <= {Lam.str(8)}   (tail beyond k={K0}: {tail.str(4)})")

# ------------------------------------------------ 5. constants of the theorem
K1a = (2 * (7 + 63) / eta).upper()
K1b = (2 * Lam / g ** 2).upper()
K1 = K1a if K1a > K1b else K1b
c4 = lo_(1 / (arb(10).sqrt() * K1))
log(f"K1 = max(140/eta = {K1a.str(6)}, 2 Lambda/g^2 = {K1b.str(6)}) = {K1.str(6)}")
log(f"surface constant c = 1/(sqrt(10) K1) >= {c4.str(6)}")
log(f"14/kappa1 = {(14/kappa1).upper().str(6)}")
req(K1 < arb("4.01e7"), "quoted K1 <= 4.01e7")
req(c4 > arb("7.8e-9") and 1 / (arb(10).sqrt() * arb("4.01e7")) > arb("7.8e-9"), "quoted c >= 7.8e-9")
req(14 / kappa1 < 3, "quoted 14/kappa1 <= 3")

# ------------------------------------------------ 6. geometry of the walking argument (surface energy)
gap = PI / 3 + 3 * at                                   # largest angle between consecutive neighbours
up = ((1 - at).sqrt() * (PI / 2 + gap).sin()).lower()   # vertical progress of one step, in units of a
side = ((1 + at).sqrt() * (-(PI / 2 + gap).cos())).upper()
req(up > arb("0.44") and side < arb("0.91"), "walking step: rises >= 0.44 a, moves sideways <= 0.91 a")
req((arb(2) * arb("0.91") / 3) * arb(2).sqrt() < (1 - at).sqrt(), "square of side 1.82 a / 3 has diameter < a sqrt(1-t)")
log(f"walking argument: rise >= {up.str(6)} a, sideways <= {side.str(6)} a")
print("LOCAL CONSTANTS: ALL CHECKS PASSED")
