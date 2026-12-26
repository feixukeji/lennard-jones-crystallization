#!/usr/bin/env python
"""Run every verification program, independent check and negative test of the package.

Usage: python replay.py [--jobs N] [--out DIR] [--only SUBSTRING ...]

Each step runs in its own process with one thread; logs go to DIR (default logs_replay/), and
DIR/summary.txt records for every step the result, the wall time and the peak memory.  With --jobs N
the steps run N at a time.  Exit status 0 iff every step passes.  Reference logs are in logs/."""
import argparse, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ENV = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1")

C = "certificates/"
STEPS = [  # name, arguments, text that must occur in the output
    ("lennard_jones", ["verify_pair.py", C + "lennard_jones.json"], "ALL CHECKS PASSED"),
    ("lennard_jones_second", ["verify_pair.py", C + "lennard_jones_second.json"], "ALL CHECKS PASSED"),
    ("local_constants", ["verify_local_constants.py"], "LOCAL CONSTANTS: ALL CHECKS PASSED"),
    ("pure_power_r12", ["verify_pure_power.py", C + "pure_power_r12.json"], "ALL CHECKS PASSED"),
    ("temperature_constants", ["verify_temperature_constants.py"], "TEMPERATURE CONSTANTS ALL CHECKS PASSED"),
    ("geometry", ["verify_geometry.py"], "GEOMETRY: ALL CHECKS PASSED"),
    ("large_exponents", ["verify_large_exponents.py", C + "large_exponents.json"], "ALL CHECKS PASSED"),
]
STEPS += [(f"exponents_q_{a:02d}_{a+1:02d}", ["verify_exponents.py", C + f"exponents/q_{a:02d}_{a+1:02d}.json"],
           "ALL CHECKS PASSED (all)") for a in range(1, 24)]
STEPS += [
    ("check_lennard_jones", ["independent/check_pair.py", C + "lennard_jones.json"], "INDEPENDENT CHECK PASSED"),
    ("check_lennard_jones_second", ["independent/check_pair.py", C + "lennard_jones_second.json"],
     "INDEPENDENT CHECK PASSED"),
    ("check_local_constants", ["independent/check_local_constants.py"], "LOCAL CONSTANTS INDEPENDENT CHECK PASSED"),
    ("check_pure_power", ["independent/check_pure_power.py", C + "pure_power_r12.json"], "INDEPENDENT CHECK PASSED"),
    ("check_temperature", ["independent/check_temperature.py"], "PASSED"),
    ("check_combinatorics", ["independent/check_combinatorics.py"], "PASSED"),
]
STEPS += [(f"check_mie_{p}", ["independent/check_mie.py", f"independent/mie_pairs/pair_{p}.json"],
           "INDEPENDENT CHECK PASSED") for p in ("3.0_2.4", "12_2.5", "30_26.5", "51_41", "56_2.2", "60_56")]
STEPS += [(f"negative_tests_{g}", ["negative_tests.py", g], "NEGATIVE TESTS PASSED")
          for g in ("pair", "exponents", "large", "pure", "temperature", "mie", "combinatorics")]


def run_step(step, out):
    name, args, expect = step
    log = os.path.join(out, name + ".log")
    t0 = time.time()
    with open(log, "w") as f:
        p = subprocess.Popen([sys.executable, "-u"] + args, cwd=HERE, env=ENV, stdout=f, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    text = open(log).read()
    ok = p.returncode == 0 and expect in text
    line = (f"{name:36s} {'PASS' if ok else 'FAIL'}  {time.time()-t0:8.1f} s  "
            f"{usage.ru_maxrss/1024:8.0f} MB")
    print(line, flush=True)
    return ok, line


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--out", default=os.path.join(HERE, "logs_replay"))
    ap.add_argument("--only", nargs="+")
    a = ap.parse_args()
    out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    steps = [s for s in STEPS if not a.only or any(x in s[0] for x in a.only)]
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        results = list(ex.map(lambda s: run_step(s, out), steps))
    n_bad = sum(not ok for ok, _ in results)
    total = (f"{len(results)} steps, {n_bad} failed, total wall time {time.time()-t0:.0f} s, jobs {a.jobs}")
    with open(os.path.join(out, "summary.txt"), "w") as f:
        f.write("".join(line + "\n" for _, line in results) + total + "\n")
    print(total)
    sys.exit(1 if n_bad else 0)


if __name__ == "__main__":
    main()
