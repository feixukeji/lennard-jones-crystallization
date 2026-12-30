# Crystallization for two-dimensional Lennard-Jones type potentials

Xulei Sun and Ruiyang Hu

[Paper, version 5](main.pdf) · [LaTeX source](main.tex) · [Verification programs](anc/verification/README.md) · [Lean project](anc/lean/README.md) · [Coverage](anc/lean/STATUS.md)

Particles in the plane interact through $V(r)=(n r^{-m}-m r^{-n})/(m-n)$ for real $2<n<m$. The case $(m,n)=(12,6)$ gives $r^{-12}-2r^{-6}$.

## Results

- Sharp Fourier minorants give the minimum energy per particle $e$ of the optimally scaled triangular lattice and uniqueness among periodic configurations. The paper also characterizes the stationary processes of minimum energy.
- The number of particles failing a fixed local lattice test is bounded linearly by the energy excess. The surface energy has order $N^{2-n/2}$ for $n<3$, $\sqrt N\log N$ for $n=3$ and $\sqrt N$ for $n>3$.
- At low temperature, for every infinite-volume Gibbs state with chemical potential in a fixed compact interval in $(e,\infty)$, the defect density and the Palm probability of a defect both lie between $c e^{-C/T}$ and $C e^{-c/T}$. The radius and tolerance in Definition 1.1 are fixed and positive.
- The pressure agrees with an anharmonic lattice reference pressure up to $C e^{-c/T}$. The paper gives its $T\log T$ and $T$ terms. Sixfold orientational correlations tend uniformly to one for $|y|\le e^{c/T}$ with a sufficiently small $c>0$.
- The canonical bounds separate temperature and geometry. For $B=\lfloor e^{\alpha/T}\rfloor$, sufficient conditions for exponential decay are given below. Theorem 1.10 gives the error terms at other sizes.

| Boundary | Sufficient conditions in addition to the ensemble definitions |
| --- | --- |
| Hard walls | $\sqrt N\ge B$ for the convex domains and densities of Section 1.3 |
| Periodic | Shortest nonzero period at least $B$ |
| Frozen | $N/b(S)\ge B^3$ and at most $O(b(S))$ incomplete Voronoi cells, where $b(S)$ counts sites with a missing nearest lattice neighbor |

The frozen estimate allows $1\le t\le t_+$ at spacing $a t^{-1/n}$. For arbitrary mobile domains permitted by Section 1.3, the bound without the incomplete-cell term holds up to the smaller scale $\lfloor e^{\alpha_1/\sqrt T}\rfloor$. The explicit bounds for (12, 6) in Theorems 1.6 and 1.7 remain available. Theorem 1.6 imposes no extra conditions on the frozen shape or shortest period.

For (12, 6) M. Colbrook obtained the sharp energy bound earlier by a different construction ([preprint](https://doi.org/10.5281/zenodo.23835694)). Section 1.5 discusses related work, including the use of mass interpolation and local lattice coordinates from [Orientational order in the hard-disk gas](https://hexagonmath.org/2612.01830v3).

## Proofs and formalization

The Lean formalization is by **Ruiyang Hu and Xulei Sun**. The [coverage table](anc/lean/STATUS.md) matches each statement of the paper to its Lean name.

Lean proves Theorems 1.2–1.5 for all real exponents $2<n<m$ and Theorems 1.6–1.7 for (12, 6). Theorem 1.7 holds for every Gibbs state. The formalization derives translation invariance and temperedness from the conditional distributions and almost sure finiteness of the normalizing integrals.

For all real $2<n<m$, the [statements](anc/lean/LJExp/Statements.lean) and [proofs](anc/lean/LJExp/Crystallization.lean) cover the remaining three results:

- **Theorem 1.8:** `LJ.Exp.exponentialBounds` proves the exponential pressure error and the two-sided exponential estimates for defect intensity and Palm probability at the zero-temperature spacing and every maximizing spacing. [The uniform pressure expansion](anc/lean/LJExp/UniformExpansion.lean) holds on compact chemical potential intervals above $e$.
- **Corollary 1.9:** `LJ.Exp.sixFold` proves the real-part estimate for all displacements. `LJ.Exp.sixFoldUniform` proves uniform convergence of the complex correlation on exponentially growing discs.
- **Theorem 1.10:** `LJ.Exp.finiteHard`, `LJ.Exp.finitePeriodic` and `LJ.Exp.finiteFrozen` prove the bounds for every positive particle number. `LJ.Exp.Finite.canonical_all` gives simultaneous constants, including both length ranges for frozen boundaries.

The proofs compare vibrational integrals at general deformed mean positions using [local lattice coordinates](anc/lean/LJExp/Atlas/Main.lean). They allow holes and changes of lattice frame. The pressure argument matches particle counts to area. The canonical argument retains the signed area term and includes hard-wall densities below the equilibrium density.

## Layout

| Path | Contents |
| --- | --- |
| `main.tex`, `main.pdf` | The paper |
| `anc/verification/` | Interval verification programs, certificates, independent checks, negative tests, the replay script `replay.py` and reference logs |
| `anc/lean/` | Lean 4.34.1 / Mathlib proofs, statement files, coverage table and axiom audits |

## Run the verification programs

This needs Linux and Python 3.11 or later with `python-flint` 0.9.0, `numpy`, `scipy` and `mpmath` (reference environment with Python 3.11.11, numpy 2.3.5, scipy 1.17.1, mpmath 1.3.0).

```sh
cd anc/verification
python3 replay.py --jobs 4
```

Each step uses one core and less than 0.4 GB of memory. The original 48 steps took 29 minutes with four jobs on an Intel Xeon Platinum 8562Y+. Version 3 adds a 49th step, `geometry`, which takes under a second. Run it alone with `python3 replay.py --only geometry`. Almost all of the time is spent in the 23 runs of `verify_exponents.py`. See [anc/verification/README.md](anc/verification/README.md).

## Build the formal proof

Use the Lean toolchain manager (elan). On a fresh installation, `lake exe cache get` in `anc/lean` can download the Mathlib cache before the build. With the pinned dependencies already built, run:

```sh
cd anc/lean
export LEAN_NUM_THREADS=2
lake build
lake env lean Audit.lean
lake env lean AuditLibrary.lean
```

`Audit.lean` checks the main theorem statements. `AuditLibrary.lean` checks the transitive axiom dependencies of every project declaration against `propext`, `Classical.choice`, `Quot.sound` and the 36 existing `native_decide` certificate axioms. The certificates trust the Lean compiler and runtime in addition to the kernel. See [build instructions](anc/lean/README.md).

## Changes in version 5

- Completed the Lean proofs of Theorem 1.8, Corollary 1.9 and Theorem 1.10. Updated the abstract, Table 1 and Section 13.2. The theorems and their written proofs are unchanged.

## Changes in version 4

- Extended Theorem 1.7 to all Gibbs states and proved temperedness in Section 11.6.
- Specified the interpolation nodes and the location of the rational coefficients in Section 5.3. Clarified the minorants for (12, 6) and the order in which the constants are chosen in Section 11.
- Added the general-exponent Gibbs and pressure results to the Lean project and a declaration-by-declaration audit.

## Changes in version 3

- Added the two-sided exponential defect bounds, the pressure comparison and expansion, the orientation estimate and the finite-volume bounds for general real exponents.
- Added the proofs for arbitrary Gibbs states and the estimates for vibrations in local lattice coordinates. The explicit theorems keep their version 2 numbering.
- Added `verify_geometry.py` to `replay.py` and supplied its reference log. Section 13.2 describes the existing formalization.

## Changes in version 2

- Extended the Lean project to Theorems 1.2–1.7, including the explicit constants for (12, 6).
- Documented the formalization and cited the preprint on the Gaussian core model ([preprint](https://doi.org/10.5281/zenodo.24694500)).

## License

Copyright 2026 Xulei Sun and Ruiyang Hu.

- The code, data and Lean formalization under `anc/` are licensed under the [Apache License 2.0](LICENSE). The files under `anc/lean/OAI/` are copied unmodified from [openai/math](https://github.com/openai/math) and remain under its Apache License 2.0.
- The paper (`main.tex` and `main.pdf`) is licensed under [CC BY 4.0](LICENSE-paper.md).
