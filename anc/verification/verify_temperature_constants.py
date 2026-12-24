#!/usr/bin/env python
"""Ball arithmetic verification of the numerical constants in the positive temperature theorems for the
Lennard-Jones potential.  Inputs from the other programs: kappa1 = 4.70 and K1 = 4.01e7
(verify_local_constants.py).

Usage: python verify_temperature_constants.py [name=value ...]
(the optional overrides of quoted constants are used by the negative tests; every override that makes a
quoted bound too strong must be rejected)."""
import sys
from flint import arb, fmpq, ctx

ctx.prec = 100
Q = dict(beta0="4e10", beta2="1e12", C2="150", C2max="2400", v2="1.545", vann="3.57", AF="1.02e13",
         C3="1.75e11", C4="52", kfree="0.318", kann="4.62", K1="4.01e7", kappa1="4.70", jac="3.394",
         cB="67", cT="64", gF="38", gF1="35", fl="29.3", fu="7.7", surf="179")
for a_ in sys.argv[1:]:
    k, v = a_.split("=")
    assert k in Q
    Q[k] = v
Q = {k: arb(v) for k, v in Q.items()}
PI = arb.pi()
E1 = arb(1).exp()
FAILS = []


def req(c, msg):
    print(("ok   " if c else "FAIL ") + msg, flush=True)
    if not c:
        FAILS.append(msg)


def Z(s):
    w = arb(s) / 2
    return 6 * w.zeta() * (w.zeta(arb(1) / 3) - w.zeta(arb(2) / 3)) / arb(3) ** w


Z6, Z12 = Z(6), Z(12)
a = (Z12 / Z6) ** (arb(1) / 6)
e = -Z6 ** 2 / (2 * Z12)
lam0 = 2 / (arb(3).sqrt() * a ** 2)
tau = arb(fmpq(1, 50))
lmax = lam0 * arb(2) ** (arb(1) / 3)

# ---- lattice shells
NSH = 400                               # norms j^2+jk+k^2 <= NSH are summed explicitly
mult = {}
for j in range(-25, 26):
    for k in range(-25, 26):
        n = j * j + j * k + k * k
        if 0 < n <= NSH:
            mult[n] = mult.get(n, 0) + 1
R0 = arb(NSH).sqrt()                    # in units of the spacing


def tail_sum(beta, spacing):
    """bound for the sum of |v|^-beta over lattice points with |v| >= R0*spacing (packing lemma)"""
    r, rho = R0 * spacing, spacing
    return 8 * (r - rho / 2) ** (2 - beta) / ((beta - 2) * rho ** 2)


# ---- C2(b) = (1/4) sum_v sup_{| t - |v| | <= 2e-6} max(|V''(t)|, |V'(t)|/t)
rr = arb("1e-6")
s_ = arb(0)
for n, m in sorted(mult.items()):
    t = a * arb(n).sqrt() + arb(0, (2 * rr).abs_upper())
    d2 = abs(156 * t ** -14 - 84 * t ** -8)
    d1 = abs(-12 * t ** -14 + 12 * t ** -8)
    s_ += m * max(d2.upper(), d1.upper(), key=lambda x: x)
s_ += arb("1.001") * (156 * tail_sum(14, a) + 84 * tail_sum(8, a))
C2 = s_ / 4
req(C2 < Q["C2"], "C2 at spacing a: %s <= %s" % (C2.upper().str(8), Q["C2"].str(5)))
bmin = a * arb(2) ** (-arb(1) / 6)      # uniform bound for b in [a 2^{-1/6}, a] (decreasing in b)
s_ = arb(0)
for n, m in sorted(mult.items()):
    t = bmin * arb(n).sqrt() - 2 * rr
    s_ += m * max((156 * t ** -14 + 84 * t ** -8).upper(), (12 * t ** -14 + 12 * t ** -8).upper(), key=lambda x: x)
s_ += arb("1.001") * (156 * tail_sum(14, bmin) + 84 * tail_sum(8, bmin))
C2max = s_ / 4
req(C2max < Q["C2max"], "C2 for a 2^{-1/6} <= b <= a: %s <= %s" % (C2max.upper().str(8), Q["C2max"].str(5)))

# ---- the volume lemma
req(2 * (1 - tau) - (1 + tau) > 0, "Heron form increasing in each variable on [1-t,1+t]^3")
f = 3 * (1 - tau) ** 2                  # value of 2(s0 s1+...) - s0^2 - ... at the lower corner
jac = 2 * f.sqrt()
req(jac > Q["jac"], "Jacobian: |det| >= %s / b^2" % Q["jac"].str(5))
req((arb(1) / 2).sqrt() < (1 - tau).sqrt(), "square of side b/2 has diameter < b sqrt(1-t)")
req((1 + tau).sqrt() < arb("1.5"), "neighbours lie in squares with offsets at most 3")
cos1 = (2 * (1 + tau) - (1 - tau)) / (2 * (1 + tau))
req(7 * cos1.acos() > 2 * PI, "a point is a neighbour of at most 6 hexagonal points")
req(((arb("1.01") + arb("0.3536") + arb("0.5")) / arb("0.5")) ** 2 < 16,
    "at most 16 frozen sites within 1.01 b of a square of side b/2")
g1 = Q["kappa1"] / 2                                      # gamma / t
V2t = 2 * PI * a ** 2 / (Q["jac"] * g1)                   # V2 * t at spacing a
Vat = PI * a ** 2 * (PI / g1).sqrt()                      # V_ann * sqrt t at spacing a
req(2 * V2t < Q["v2"], "two-bond integral: V2 <= v (b/a)^2 / (2t)")
req(Vat < Q["vann"], "one-bond integral at spacing a: V_ann <= %s / sqrt t" % Q["vann"].str(4))
V2lo = 2 * PI * a ** 2 / (Q["jac"] * g1)
req((a ** 2 / 4) / V2lo < Q["kfree"], "V_free / V2 <= %s t" % Q["kfree"].str(4))
req(Vat / V2lo < Q["kann"], "V_ann / V2 <= %s sqrt t" % Q["kann"].str(4))
req(Q["kfree"] ** 7 * Q["kann"] ** 6 < arb("3.2"), "prefactor 3.2")
t0 = Q["beta0"] / 2
val = arb("3.2").log() + 10 * t0.log() - t0 / (2 * Q["K1"])
req(val < 0 and t0 > 20 * Q["K1"], "3.2 t^10 exp(-t/(2 K1)) <= 1 for t >= beta0/2  (log at beta0/2: %s)" % val.str(5))

# ---- frozen boundary
AF = 16 * E1 * 2 * arb(65) ** 6 * Q["v2"]
req(AF < Q["AF"], "A_F = 16 e 2 65^6 v = %s <= %s" % (AF.str(6), Q["AF"].str(4)))
x = (Q["AF"] * E1 * Q["C2max"] / PI).log()
req(x < Q["gF"], "ln(A_F e C2 / pi) = %s <= %s  (compressed)" % (x.str(6), Q["gF"].str(4)))
x = (Q["AF"] * E1 * Q["C2"] / PI).log()
req(x < Q["gF1"], "ln(A_F e C2 / pi) = %s <= %s  (spacing a)" % (x.str(6), Q["gF1"].str(4)))
x = (Q["AF"] / 2).log()
y = (E1 * Q["C2max"] / PI).log()
req(x < Q["fl"] and y < Q["fu"], "free energy: ln(A_F/2) = %s, ln(e C2/pi) = %s" % (x.str(6), y.str(6)))
req(1 / (Q["C2"] * Q["beta0"]) < arb("1e-12"), "ball radius (C2 beta)^(-1/2) <= 1e-6")

# ---- hard walls
s_ = 16 + 16 + sum(((arb(j) - fmpq(1, 2)) ** -4 for j in range(2, 200)), arb(0)) + arb(1) / (3 * arb("198.5") ** 3)
req(s_ < arb("32.3"), "sum_j (max(1,j)-1/2)^-4 = %s <= 32.3" % s_.str(6))
bp = arb("0.998") * a
req(8 / (PI * bp) * 2 * bp ** -6 * arb("32.3") < Q["surf"], "perimeter coefficient %s" % Q["surf"].str(4))
req(2 * bp ** -6 * arb("32.3") < 70, "additive coefficient 70")
r0l = (a / 100) * lam0
req(r0l < arb("0.0117"), "r0 lambda0 <= 0.0117")
req((1 - arb("0.002")).sqrt() > arb("0.998"), "b' >= 0.998 a")
eps = arb("0.002")
req(abs(e) * (((1 - eps) ** -3 - 1) / eps) ** 2 * arb("0.0117") ** 2 < arb("0.0043"), "N (e_b' - e) <= 0.0043 kappa^2")
S0 = 2 * arb(49) ** 6
x = 2 * (E1 * E1 * S0 * Q["v2"] * Q["C2max"] / PI).log()
req(x < Q["cB"], "c_B - 2 ln c_m = %s <= %s" % (x.str(6), Q["cB"].str(4)))

# ---- periodic boundary conditions
AC = 4 * E1 * S0 * Q["v2"]
x = 2 * (AC * E1 * Q["C2"] / PI).log()
req(x < Q["cT"], "2 ln(A_C e C2 / pi) = %s <= %s" % (x.str(6), Q["cT"].str(4)))
req(Q["kfree"] * Q["kann"] < arb("1.5"), "extra factor 1.5 t^(3/2)")
req(arb(3).sqrt() / 2 < (1 - tau).sqrt() and (1 + tau).sqrt() * 4 / arb(3).sqrt() < 3,
    "rhombic cells of side a/2: diameter and offsets")
req(2 * arb("3").log() - 3 * arb(2).log() < 1, "2 ln(1 + 1.5 (beta/2)^(3/2)) <= 3 ln beta + 1")

# ---- infinite volume
C3 = 4 / a ** 2 * S0 * Q["v2"]
req(C3 < Q["C3"], "C3 = (4/a^2) 2 49^6 v = %s <= %s" % (C3.str(6), Q["C3"].str(4)))
C4 = lmax * (E1 * Q["C2max"] * Q["C3"] / PI).log() + 1
req(C4 < Q["C4"], "C4 = lambda_max ln(e C2 C3 / pi) + 1 = %s <= %s" % (C4.str(6), Q["C4"].str(4)))
L2 = (Q["beta2"] / Q["C3"]).log()
req(L2 > arb("1.7"), "L = ln(beta/C3) >= 1.7 for beta >= beta2 (value %s)" % L2.str(5))
req(4 * (Q["C4"] + lmax / 6) < 250, "case A:  d <= 250 T")
lb2 = Q["beta2"].log()
req(4 * Q["C4"] < 250 and 16 * lmax / (6 * abs(e)) * lb2 ** 3 / Q["beta2"] < 250, "case B:  d <= 250 T")
gap = arb(250) / (40 * lb2) + lmax / (6 * arb("1.7"))
req(gap < lam0 / 2, "case A density: lambda_b - rho <= %s < lambda0/2" % gap.str(5))
req(500 / lam0 < 430, "Palm probability: 250 / (lambda0/2) <= 430")
req(lam0 > arb("1.17") and lmax < arb("1.49"), "densities")
# mu(t), p(t) for the compressed crystal (identities, checked at sample points)
for t in (arb("1.1"), arb("1.7")):
    b = a * t ** (-arb(1) / 6)
    eb = (Z12 * b ** -12 - 2 * Z6 * b ** -6) / 2
    req((eb - abs(e) * (t ** 2 - 2 * t)).abs_upper() < arb("1e-20"), "e_b = |e|(t^2-2t)")
    h0 = -2 * e * t + a ** -12 * (t ** 2 - t) * 5 * Z12
    c0 = a ** -12 * (t ** 2 - t) * 6 * Z12
    req((c0 / 2 - h0 / 2 - eb).abs_upper() < arb("1e-20"), "e_b = (c_b - h_b(0))/2")
    req((c0 - h0 / 2 - abs(e) * (7 * t ** 2 - 8 * t)).abs_upper() < arb("1e-20"), "mu_b = c_b - h_b(0)/2 = |e|(7t^2-8t)")
    mu = abs(e) * (7 * t ** 2 - 8 * t)
    req(((eb - e) / (mu - e) - (t - 1) / (7 * t - 1)).abs_upper() < arb("1e-20"), "(e_b-e)/(mu-e) = (t-1)/(7t-1)")

print("TEMPERATURE CONSTANTS " + ("ALL CHECKS PASSED" if not FAILS else f"FAILED ({len(FAILS)})"))
sys.exit(1 if FAILS else 0)
