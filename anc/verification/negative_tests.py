#!/usr/bin/env python
"""Negative tests: every corrupted certificate, corrupted constant and mutated copy of a program below
must be REJECTED (nonzero exit status and a FAIL line).  They guard against programs that accept everything.

Usage: python negative_tests.py [group ...]      groups: pair exponents large pure temperature mie combinatorics
Nothing in the package is modified: the tests run in a temporary copy of this directory."""
import json, os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
TMP = tempfile.mkdtemp(prefix="negative_tests_")
W = os.path.join(TMP, "v")
shutil.copytree(HERE, W, ignore=shutil.ignore_patterns("logs", "logs_replay", "__pycache__"))
ENV = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1")
failed = []


def run(args, env=None):
    e = dict(ENV, **(env or {}))
    return subprocess.run([sys.executable] + args, cwd=W, env=e, capture_output=True, text=True, timeout=3000)


def rejected(name, args, env=None):
    t0 = time.time()
    try:
        p = run(args, env)
    except subprocess.TimeoutExpired:
        print(f"{name}: NOT REJECTED (timeout)", flush=True)
        failed.append(name)
        return
    lines = [ln for ln in p.stdout.splitlines() if "FAIL" in ln]
    ok = p.returncode != 0 and bool(lines)
    why = lines[0][:110] if lines else (p.stderr.strip().splitlines() or [""])[-1][:110]
    print(f"{name}: {'rejected' if ok else 'NOT REJECTED'}  [{why}]  {time.time()-t0:.0f}s", flush=True)
    if not ok:
        failed.append(name)


def generate(args, env=None):
    p = run(args, env)
    if p.returncode != 0:
        raise RuntimeError("generator failed: " + " ".join(args) + "\n" + p.stderr)


def perturb(src, dst, path, delta=1e-3):
    """add delta to the reference coefficient found at path = (list name, [k,] key, index)"""
    c = json.load(open(os.path.join(W, src)))
    node = c
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = float.hex(float.fromhex(node[path[-1]]) + delta)
    json.dump(c, open(os.path.join(W, dst), "w"))


def mutant(base, name, old, new):
    """copy of the program base with one string replaced, in the same directory"""
    s = open(os.path.join(W, base)).read()
    assert s.count(old) == 1, (base, old)
    out = os.path.join(os.path.dirname(base), f"mutant_{name}.py")
    open(os.path.join(W, out), "w").write(s.replace(old, new))
    return out


def group_pair():
    cert = "certificates/lennard_jones.json"
    perturb(cert, "coef.json", ("list1", "d", 2))
    perturb(cert, "farcoef.json", ("list2", "c", 40))
    gen = "generators/make_pair_certificate.py"
    # exact interpolants with wrong extra coordinates: all contacts hold, the sign conditions do not
    generate([gen, "--extras", "19/10,8,1/2,4,-39/10,1/2", "--out", "badC.json"])
    generate([gen, "--extras", "19/10,8,-1/2,6,-39/10,1/2", "--out", "badc0.json"])
    generate([gen, "--extras", "0,0,0,0,0,0", "--out", "zero.json"])
    for f in ("coef", "farcoef", "badC", "badc0", "zero"):
        rejected(f"pair certificate {f}: verify_pair", ["verify_pair.py", f + ".json"])
        rejected(f"pair certificate {f}: check_pair", ["independent/check_pair.py", f + ".json"])
    for name, old, new in (
            ("dual_sign", "t = [-sum((E[j] * V[k - j]", "t = [sum((E[j] * V[k - j]"),
            ("kernel", "return I / (b * (t + I * hh))", "return I / (b * (t + 2 * I * hh))"),
            ("spacing", "a_lat = (Zm / Zn) ** (arb(1) / (m_exp - n_exp))",
             "a_lat = (Zm / Zn) ** (arb(1) / (m_exp - n_exp)) * arb('1.0001')"),
            ("swap_kernel", "vb = acb_mat([[MU[1][q] * e2[q], MU[0][q] * e2[q]] for q in range(NT)])",
             "vb = acb_mat([[MU[0][q] * e2[q], MU[1][q] * e2[q]] for q in range(NT)])")):
        rejected(f"mutated verify_pair ({name})", [mutant("verify_pair.py", name, old, new), cert])
    for name, old, new in (
            ("weight", "wt = Am * tg ** (Pm - 1) / gamma(Pm)", "wt = 1.01 * Am * tg ** (Pm - 1) / gamma(Pm)"),
            ("transform", "return kap * (j0(2 * kap * np.outer(np.sqrt(s), wq)) @ G[i])",
             "return kap * (j0(1.999 * kap * np.outer(np.sqrt(s), wq)) @ G[i])")):
        rejected(f"mutated check_pair ({name})", [mutant("independent/check_pair.py", name, old, new), cert])


def group_exponents():
    gen = "generators/make_exponent_certificate.py"
    c23 = "certificates/exponents/q_02_03.json"
    c12 = "certificates/exponents/q_01_02.json"
    perturb(c23, "e23_coef.json", ("list1", 0, "d", 2))
    perturb(c12, "e12_coef.json", ("list1", 0, "d", 2))
    zero = json.dumps([["0"] * 6])
    generate([gen, "2", "e23_zero.json", zero])
    generate([gen, "1", "e12_zero.json", zero])
    d = json.load(open(os.path.join(W, c23)))["d"]
    from fractions import Fraction
    d[0][5] = str(Fraction(d[0][5]) - 1)
    generate([gen, "2", "e23_badC.json", json.dumps(d)])
    for f in ("e23_coef", "e23_zero", "e23_badC", "e12_coef", "e12_zero"):
        rejected(f"exponent certificate {f}", ["verify_exponents.py", f + ".json"])
    for name, old, new, cert in (
            ("dual_sign", "f.append(-pref * pw * Ev / fact[bb])", "f.append(pref * pw * Ev / fact[bb])", c23),
            ("normalisation", "return (q + 1).gamma() * Z2q(q)", "return q.gamma() * Z2q(q)", c23),
            ("chebyshev", "DCT = arb_mat([[2 * (PI * k * (2 * i + 1) / (2 * J + 2)).cos() / (J + 1)",
             "DCT = arb_mat([[2 * (PI * k * (2 * i + 1) / (2 * J + 3)).cos() / (J + 1)", c23),
            ("origin_sign", "c = -kappa * tau0 ** (q - 1) * (tau0.log() * rho1 + drho1)",
             "c = kappa * tau0 ** (q - 1) * (tau0.log() * rho1 + drho1)", c12)):
        rejected(f"mutated verify_exponents ({name})", [mutant("verify_exponents.py", name, old, new), cert])


def group_large():
    cert = "certificates/large_exponents.json"
    perturb(cert, "limit_coef.json", ("list1", "d", 2))
    gen = "generators/make_large_exponent_certificate.py"
    generate([gen, "limit_sign.json", "0,135831/10000,1,0,-12115/1000,1"])
    generate([gen, "limit_zero.json", "0,0,0,0,0,0"])
    for f in ("limit_coef", "limit_sign", "limit_zero"):
        rejected(f"large exponent certificate {f}", ["verify_large_exponents.py", f + ".json"])
    for name, old, new in (
            ("data", "t0v = -(pth.exp()) / 6", "t0v = -(pth.exp()) / 5"),
            ("target", "f = (s * pth).exp() * (c * (1 - (1 + u) * (-u).exp()) - (2 - c)) / 6",
             "f = (s * pth).exp() * (c * (1 - (1 + 2 * u) * (-u).exp()) - (2 - c)) / 6"),
            ("kernel", "return I / (b * (t + I * hh))", "return I / (b * (t + 2 * I * hh))")):
        rejected(f"mutated verify_large_exponents ({name})",
                 [mutant("verify_large_exponents.py", name, old, new), cert])


def group_pure():
    cert = "certificates/pure_power_r12.json"
    perturb(cert, "pure_coef.json", ("list1", "d", 2))
    gen = "generators/make_pure_power_certificate.py"
    generate([gen, "6", "pure_zero.json", "0,0,0,0,0,0"])
    generate([gen, "6", "pure_sign.json", "0,71/10,1/2,41/5,0,-1/2"])
    for f in ("pure_coef", "pure_zero", "pure_sign"):
        rejected(f"pure power certificate {f}: verify_pure_power", ["verify_pure_power.py", f + ".json"])
        rejected(f"pure power certificate {f}: check_pure_power", ["independent/check_pure_power.py", f + ".json"])
    for name, old, new in (
            ("frequency_zero", "hhat0_target = P_ * Zq", "hhat0_target = (P_ + 1) * Zq"),
            ("dual_sign", "t = [-sum((E[j] * V[k - j]", "t = [sum((E[j] * V[k - j]"),
            ("kernel", "return I / (b * (t + I * hh))", "return I / (b * (t + 2 * I * hh))")):
        rejected(f"mutated verify_pure_power ({name})", [mutant("verify_pure_power.py", name, old, new), cert])


def group_temperature():
    for bad in ("beta0=1e9", "C2=100", "C2max=1000", "v2=1.4", "vann=3.4", "AF=9e12", "C3=1.7e11", "C4=50",
                "kann=4.5", "K1=4e8", "jac=3.40", "cB=66", "cT=63", "gF=37", "fl=29.2", "surf=170"):
        rejected(f"temperature constant {bad}", ["verify_temperature_constants.py", bad])
    rejected("check_temperature with h_6 scaled by 1.001", ["independent/check_temperature.py"],
             env=dict(LJ_H6_SCALE="1.001"))


def group_mie():
    src = "independent/mie_pairs/pair_12_2.5.json"
    perturb(src, "mie_coef.json", ("list1", "d", 2))
    generate(["generators/make_mie_pair.py", "12", "2.5", "mie_zero.json"], env=dict(LJ_EXTRA_SCALE="0"))
    for f in ("mie_coef", "mie_zero"):
        rejected(f"Mie pair {f}: check_mie", ["independent/check_mie.py", f + ".json"])


def group_combinatorics():
    rejected("elimination scheme without the frozen-anchor case", ["independent/check_combinatorics.py", "--no-type1"])


GROUPS = dict(pair=group_pair, exponents=group_exponents, large=group_large, pure=group_pure,
              temperature=group_temperature, mie=group_mie, combinatorics=group_combinatorics)

for g in (sys.argv[1:] or list(GROUPS)):
    print(f"--- {g}", flush=True)
    GROUPS[g]()
shutil.rmtree(TMP, ignore_errors=True)
if failed:
    print("NEGATIVE TESTS FAILED:", failed)
    sys.exit(1)
print("NEGATIVE TESTS PASSED: every corrupted input was rejected")
