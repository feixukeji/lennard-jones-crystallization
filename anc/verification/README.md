# Interval verification

These programs verify the numerical inequalities used in the paper. They use ball arithmetic (`python-flint`, an interface to Arb). A certificate is a list of floating point numbers, read as exact binary rationals, and a few rational parameters; every property that is used is checked again by the verifier. How the certificates were produced plays no role in the proof.

## Replay

```sh
python3 replay.py --jobs 4                  # everything
python3 replay.py --only lennard            # steps whose name contains "lennard"
python3 verify_pair.py certificates/lennard_jones.json
```

`replay.py` writes one log per step and `summary.txt` (result, wall time, peak memory) to `logs_replay/`. The logs of the reference run are in `logs/`. The file `logs/summary.txt` lists the time and memory of the 48 original steps. The geometry check has its own reference log. A verifier stops at the first failed inequality and exits with a nonzero status.

## Verifiers

| Program | What it proves | Paper |
| --- | --- | --- |
| `verify_pair.py` | The sign conditions for the exact interpolation solution, for one potential with even exponents; used for (12, 6) | Section 4 |
| `verify_pure_power.py` | The minorant of r^-12 which is sharp for the unit lattice | Section 4.5 |
| `verify_exponents.py` | Monotonicity in the exponent q = n/2 on one unit interval; 23 certificates cover 1 < q <= 24 | Section 5.3 |
| `verify_large_exponents.py` | The same for all q >= 24, and the sticky disk certificate | Sections 5.4, 5.5 |
| `verify_local_constants.py` | The inputs (N1)-(N4) and the explicit constant K_1 = 4.01e7 | Section 7.3 |
| `verify_temperature_constants.py` | The explicit constants for Theorems 1.6 and 1.7 | Sections 9, 10 |
| `verify_geometry.py` | Circumradius, altitude, exclusion and separation estimates for the hexagonal neighbourhood | Appendix A |

In the programs the damping parameter θ = 2/5 of the paper is called `h`, and Π(s) is the sine product `P(s)`.

`certificates/`: `lennard_jones.json` (the function used in the paper for (12, 6)), `lennard_jones_second.json` (a second, different certificate for the same potential), `pure_power_r12.json`, `large_exponents.json`, and `exponents/q_AA_BB.json` for the interval [AA, BB].

## Independent checks

The programs in `independent/` are written from the definitions, in double precision, and share no code with the verifiers. They are tests, not proofs.

| Program | Checks |
| --- | --- |
| `check_pair.py` | h from the product formula and numerical Hankel transforms: contacts, signs, values at the origin, Poisson summation on five lattices |
| `check_mie.py` | The same for real exponent pairs, built by integrating the data d(q) of the certificates (`mie_pairs/`) |
| `check_pure_power.py` | The minorant of r^-12 |
| `check_local_constants.py` | The inequalities of the local theory, on random and special configurations |
| `check_temperature.py` | Identities for frozen boundaries and compressed lattices, and a Monte Carlo test |
| `check_combinatorics.py` | The lattice form classification and the order of location in the volume lemma on random configurations |

## Negative tests

`negative_tests.py` corrupts certificates, replaces the fixed data by wrong values for which all contact conditions still hold, changes quoted constants, and alters single formulas in copies of the programs. Each such input must be rejected. It works in a temporary directory.

## Generators (not part of the proof)

`generators/` contains the programs which produced the certificates: `make_pair_certificate.py`, `make_pure_power_certificate.py`, `make_exponent_certificate.py`, `make_large_exponent_certificate.py` and `make_mie_pair.py`. They use linear programming and solve truncated linear systems in double precision. The negative tests use them to build wrong certificates.
