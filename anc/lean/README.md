# Lean formalization

The Lean formalization is by Ruiyang Hu and Xulei Sun. It uses Lean 4.34.1 and the Mathlib revision pinned in `lakefile.toml`. [Coverage](STATUS.md) lists the statements, hypotheses and differences between the formal and written proofs.

The project proves Theorems 1.2–1.8, Corollary 1.9 and Theorem 1.10. Theorem 1.7 applies to every Gibbs state of the (12, 6) potential. For all real `2 < n < m`, the low-temperature results include the two-sided exponential defect bounds, the pressure comparison and uniform expansion, sixfold correlations on exponentially growing discs, and the three canonical bounds for every positive particle number.

For the last three statements start with [the definitions](LJExp/Statements.lean), [the proofs](LJExp/Crystallization.lean) and [the uniform expansion](LJExp/UniformExpansion.lean). The proofs include the retained-site integral estimate for general deformed mean positions.

## Build

Run these commands from this directory. On a fresh installation, `lake exe cache get` can first download the Mathlib cache. Skip that step if the pinned dependencies are already built.

```sh
export LEAN_NUM_THREADS=2
lake build
lake env lean Audit.lean
lake env lean AuditLibrary.lean
```

`Audit.lean` checks the main theorem types and prints their axioms. `AuditLibrary.lean` checks each project declaration, including private and generated declarations, and fails on any unexpected axiom. Set `LJ_AUDIT_VERBOSE=1` to print each declaration and its dependencies.

A clean two-thread build with prebuilt Mathlib took 65 minutes 56 seconds. The library audit checked 18,316 declarations, including 14,660 theorems, in 809 modules with declarations. Of these declarations, 17,751 depend only on the three standard axioms and 565 also use existing numerical certificates.

## Where to read the statements

See `LJ/Statement.lean`, `LJ/StatementMinorant.lean`, `LJLocal/Statement*.lean`, `LJExp/Defs.lean`, `LJExp/AllStates.lean`, `LJExp/UniformExpansion.lean` and `LJExp/Statements.lean`. The spacing `a` and energy `e` are defined by lattice sums.

All real exponents 2 < n < m, namespace `LJ.Gen`:

| Name | Content |
| --- | --- |
| `sharpMinorants` | Theorem 1.2, sharp minorants |
| `groundStates`, `periodicGround`, `stationaryGround` | Theorem 1.3 (a), (b), (c) |
| `localOrder` | Theorem 1.4, with a constant K max(R, a)^6 / eps^2 |
| `surfaceEnergy` | Theorem 1.5, all three cases n < 3, n = 3, n > 3 |
| `infiniteConfigurations` | Infinite configurations |
| `pureMinorants` | Interpolating minorants of the powers \|x\|^(-2q), q > 1 |
| `stickyLimit`, `stickyMinorant`, `stickyContacts` | The sticky disc limit |

The potential (12, 6):

| Name | Content |
| --- | --- |
| `LJ.sharpMinorant`, `LJ.pureMinorant` | Sharp minorants of V and of r^-12 |
| `LJ.Local.localOrderExplicit`, `localOrderPeriodicExplicit`, `localOrderFrozenExplicit` | Theorem 1.4 with the constant C(R, eps) of the paper |
| `LJ.Local.surfaceEnergyExplicit` | The lower bound 7.8e-9 sqrt(N) |
| `LJ.Local.canonicalFrozen`, `canonicalHardWall`, `canonicalPeriodic` | Theorem 1.6 (a), (b), (c) |
| `LJ.Local.numericalValues` | a = 0.990193636... and e = -3.382123478611... |
| `LJ.Local.defectsLower` | At least sqrt(N/10) defective points |
| `LJ.Local.frozenFree`, `hardWallFree` | Free energies |
| `LJ.Exp.gibbsStatesDLR` | Theorem 1.7, including translation invariance, for all Gibbs states |
| `LJ.Local.stationaryGround` | Theorem 1.3 (c) |
| `LJ.energyBound` | E(X) > eN for every set of N >= 2 points, and min E/N tends to e |
| `LJ.periodicUniqueness` | Among periodic configurations only isometric copies of the optimal triangular lattice have energy e per particle |
| `LJ.Local.localOrder` | The number of particles without local triangular order is at most a constant times the excess |
| `LJ.Local.smallExcess`, `LJ.Local.groundStates` | Consequences for configurations of small excess and for minimizers |
| `LJ.Local.surfaceEnergy` | The minimal excess of N points has order sqrt(N) |
| `LJ.Local.infiniteConfigurations` | Infinite configurations |
| `LJ.Local.localOrderPeriodic` | Local order for periodic configurations |
| `LJ.Local.hardWallGibbs` | Positive temperature, hard walls |
| `LJ.Local.periodicGibbs` | Positive temperature, periodic boundary conditions |

Positive temperature for all real `2 < n < m`, namespace `LJ.Exp`:

| Name | Content |
| --- | --- |
| `gibbsExists`, `gibbsStationary`, `gibbsTempered` | Existence, translation invariance and almost sure temperedness |
| `subgrad` | Equation (11.17), with both parameters varied |
| `exponentialBounds`, `defectUpper` | Theorem 1.8, exponential pressure error and two-sided bounds for defect intensity and Palm probability at the zero-temperature spacing and every maximizing spacing; upper bounds at the zero-temperature spacing independent of the reference parameters |
| `defectLower` | Theorem 1.8, lower bounds at every spacing in `(0, 2a]` |
| `uniformPressureExpansion` | Theorem 1.8, expansion with uniform `o(T)` on compact intervals |
| `vibrational_reference` | Uniform convergence of the vibrational integral, continuity and attainment for every `β > 0` |
| `reference_linear` | Exponential lower bounds and `C T` upper bounds for defects at both choices of spacing, and `C T` error in the reference pressure |
| `Transport.physical_approximation` | Exponentially small error for the restricted torus integral at an exponentially large period |
| `pressure_ge_pRef`, `trial_square_lower` | Theorem 1.8, lower bound on pressure with exponential error, and its finite-square version |
| `Comparison.sectors`, `Comparison.class_bound`, `Comparison.restricted_sum` | High-energy contribution, centering the displacements and summation over labels for the upper bound |
| `Labels.lemma_code`, `Labels.code_config` | Measurable labelling, prefix-free words and their length bound for a class mean |
| `Faces.square_area`, `Faces.area_linear` | Total area and its first variation for the triangles of passing stars |
| `Pinned.uniform_cut`, `Pinned.lattice_upper`, `Pinned.lattice_vibrations` | Upper estimate for pinned pieces of one exact lattice, with the collar specified in [STATUS.md](STATUS.md) |
| `Atlas.graph_pressure_wide`, `Atlas.replace_work`, `Atlas.intrinsic_error` | Comparison with the torus in local coordinates, including the signed first variation |
| `Comparison.keptUpper`, `Comparison.of_vibration` | Bound for the centred integral of the retained sites and its application to the exponential bounds |
| `pressure_size` | Error in the finite-square pressure bounded by `C L^(-min(1/2,(n-2)/4))` |
| `defect_linear`, `density_rate` | Uniform bounds `C T` for defects and `C √T` for the density error at the zero-temperature spacing |
| `sixfold_polynomial`, `sixfold_polynomial_uniform` | Sixfold correlation and uniform convergence up to `β^α`, `0 < α < 1/2` |
| `sixFold`, `sixFoldUniform` | Corollary 1.9, the real-part estimate for every displacement and uniform convergence of the complex correlation on exponential scales |
| `finiteHard`, `finitePeriodic`, `finiteFrozen` | Theorem 1.10 for every size, including both frozen ranges |
| `Finite.canonical_all` | A common exponent, constant and temperature threshold for the three boundary conditions |
| `Finite.frozen_linear`, `Finite.hard_linear`, `Finite.periodic_linear` | Thermal error `C T` at every size; exponential bound for frozen and periodic systems with `N ≤ α β` |
| `Finite.frozen_linear_size`, `Finite.hard_linear_size`, `Finite.periodic_linear_size` | Additional estimates on the size ranges specified in [STATUS.md](STATUS.md) |

## Layout

| Path | Content |
| --- | --- |
| `LJ/` | Energy bound and periodic uniqueness; `LJ/Num/` proves that the checkers are sound, `LJ/Cert/` runs them; `LJ/Mix/` and `LJ/Gen/` treat general exponents |
| `LJCheck/` | The numerical checkers, in fixed point ball arithmetic over the integers |
| `LJLocal/` | Local order, surface energy and positive temperature |
| `LJExp/` | Infinite-volume Gibbs states, pressure expansion and low-temperature estimates |
| `LJLow/` | Modules from the same authors' low-temperature project used by the above proofs |
| `OAI/` | Files copied unmodified from the OpenAI mathematics repository, see `OAI/NOTICE.md` |
| `data/` | Input of the checkers: quadrature nodes, reference coefficients, approximate inverses |
| `scripts/generate_data.py`, `generate_pure.py`, `generate_tau.py` | Generators of `data/`; their output is verified in Lean and need not be trusted |

## Axioms

There is no `sorry`. The unconditional theorems depend on `propext`, `Classical.choice`, `Quot.sound` and on axioms generated by `native_decide`, one for each numerical check in `LJ/Cert/` that is used: twelve for the first theorems on (12, 6), at most 25 for the theorems on general exponents, 36 in all. They therefore trust the Lean compiler and runtime in addition to the kernel. The versions which take the numerical certificate as a premise (names ending in `_of_certificate`) depend only on the three standard axioms.
