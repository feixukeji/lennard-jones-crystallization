# Crystallization for two-dimensional Lennard-Jones type potentials

Xulei Sun and Ruiyang Hu

[Paper, version 4](main.pdf) · [LaTeX source](main.tex) · [Verification programs](anc/verification/README.md) · [Lean project](anc/lean/README.md) · [Coverage](anc/lean/STATUS.md)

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

The Lean formalization is by **Ruiyang Hu and Xulei Sun**. Table 1 and the [coverage table](anc/lean/STATUS.md) distinguish the written proofs from the results checked in Lean.

Lean proves Theorems 1.2–1.5 for all real exponents $2<n<m$ and Theorems 1.6–1.7 for (12, 6). Theorem 1.7 holds for every Gibbs state. The formalization derives translation invariance and temperedness from the conditional distributions and almost sure finiteness of the normalizing integrals.

For general exponents, Lean proves existence of Gibbs states, the joint pressure subgradient inequality, the exponential lower bounds on defects and the uniform pressure expansion in Theorem 1.8. It proves convergence of the vibrational integral and attainment of the reference maximum for all positive temperatures. The pressure lower bound $p\ge p_{\rm ref}-Ce^{-c/T}$ is proved. On compact chemical potential intervals above $e$, the unconditional upper bound is $CT$ for $p-p_{\rm ref}$ and for defect intensity and Palm probability at both choices of spacing.

The labelling and code length estimates, the area bound for the triangles and the cost of deleting marked sites have Lean proofs. Lean proves the vibrational upper estimate for pieces of one exact lattice with a filled collar around the free sites and at least one pinned site. For the exponential upper bounds in Theorem 1.8 the comparison is still needed at general deformed mean positions. [KeptUpper](anc/lean/LJExp/Comparison/Vibration.lean#L21) states the remaining estimate.

Lean also proves uniform convergence of sixfold correlations for $|y|\le\beta^\alpha$, $0<\alpha<1/2$, and derives the exponential range of Corollary 1.9 from the exponential defect upper bound. For Theorem 1.10, Lean proves a thermal error $CT$ at every size and the stated geometric bounds on [explicit size ranges](anc/lean/STATUS.md). For frozen and periodic systems it also proves exponential decay when $N\le\alpha\beta$.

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

This needs the Lean toolchain manager (elan) and network access for the Mathlib cache.

```sh
cd anc/lean
export LEAN_NUM_THREADS=4
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditLibrary.lean
```

`Audit.lean` checks the main theorem statements. `AuditLibrary.lean` checks the transitive axiom dependencies of every project declaration against `propext`, `Classical.choice`, `Quot.sound` and the 36 existing `native_decide` certificate axioms. The certificates trust the Lean compiler and runtime in addition to the kernel. See [build instructions](anc/lean/README.md).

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
