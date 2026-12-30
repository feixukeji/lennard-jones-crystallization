# Version 4: the paper and the formalization

"Proved" means: compiled by Lean without `sorry`. Trust base: `propext`, `Classical.choice`,
`Quot.sound`, and one axiom per `native_decide` certificate (the Lean compiler is trusted there).

## Statements of the paper

| Paper | Lean | State |
|---|---|---|
| Thm minorants, (12,6) | `LJ.sharpMinorant` (`LJ/Pure.lean`) | proved |
| Thm minorants, general real `2 < n < m` | `LJ.Gen.sharpMinorants` (`LJLocal/GenMin.lean`) | proved |
| `a = 0.990193636…`, `e = -3.382123478611…`, (12,6) | `LJ.Local.numericalValues` (`LJLocal/Numeric.lean`) | proved |
| facts on `V`, `a`, `e` in the definitions | `LJ.Gen.spacingFacts` (`LJLocal/GenSpacing.lean`) | proved |
| Prop. pure power, `r⁻¹²` | `LJ.pureMinorant` (`LJ/Pure.lean`) | proved |
| Cor. all pure powers, `q > 1` real | `LJ.Gen.pureMinorants` (`LJLocal/GenMin.lean`) | proved |
| Prop. sticky disc | `LJ.Gen.stickyMinorant`, `stickyContacts`, `stickyLimit` (`LJLocal/Sticky.lean`) | proved |
| Thm ground (a), (b), (12,6) | `LJ.energyBound`, `LJ.periodicUniqueness` | proved |
| Thm ground (c), stationary point processes, (12,6), with converse | `LJ.Local.stationaryGround` (`LJLocal/Point.lean`) | proved |
| Thm ground (a), (b), (c), general exponents | `LJ.Gen.groundStates` (`GenUpper.lean`), `LJ.Gen.periodicGround` (`GenPer.lean`), `LJ.Gen.stationaryGround` (`GenPoint.lean`) | proved |
| Thm local, (12,6), some constant | `LJ.Local.localOrder` | proved |
| Thm local, (12,6), explicit `C(R,ε)`, free | `LJ.Local.localOrderExplicit` (`LJLocal/Exact.lean`) | proved |
| Thm local, (12,6), explicit `C(R,ε)`, periodic | `LJ.Local.localOrderPeriodicExplicit` | proved |
| Thm local, (12,6), frozen boundary (B), spacing `ℓ` | `LJ.Local.localOrderFrozenExplicit` (`LJLocal/Frozen.lean`) | proved |
| Thm local, general exponents, `C(R,ε) = K max(R,a)⁶ ε⁻²` | `LJ.Gen.localOrder` (`LJLocal/GenBase.lean`) | proved |
| Thm surface, (12,6), some constant | `LJ.Local.surfaceEnergy` | proved |
| Thm surface, lower bound `7.8e-9 √N`, (12,6) | `LJ.Local.surfaceEnergyExplicit` (`LJLocal/Exact.lean`) | proved |
| Thm surface, general exponents (`Σ_n(N)`) | `LJ.Gen.surfaceEnergy` (`LJLocal/GenSurf.lean`) | proved |
| Cor. infinite configurations, (12,6) | `LJ.Local.infiniteConfigurations` | proved |
| Cor. infinite configurations, general exponents | `LJ.Gen.infiniteConfigurations` (`LJLocal/GenInf.lean`) | proved |
| Thm canonical (a), frozen boundary, `76 C(R,ε) T` | `LJ.Local.canonicalFrozen` (`LJLocal/CanonFrozen.lean`) | proved |
| Thm canonical (b), (c), some constants | `hardWallGibbs`, `periodicGibbs` | proved |
| Thm canonical (b), hard walls, explicit `c_B`, `180k+70` | `LJ.Local.canonicalHardWall`, `cB_le` (`LJLocal/CanonHard.lean`) | proved |
| Thm canonical (c), periodic, explicit | `LJ.Local.canonicalPeriodic` (`LJLocal/CanonPer.lean`) | proved |
| at least `√(N/10)` defective points | `LJ.Local.defectsLower` (`LJLocal/Defects.lean`) | proved |
| free energies, lower bounds for `E δ` | `LJ.Local.frozenFree`, `LJ.Local.hardWallFree` (`LJLocal/CanonFree.lean`) | proved |
| Theorem 1.7 (a)–(c), (12,6), all Gibbs states | `LJ.Exp.gibbsStatesDLR` (`LJExp/AllStates.lean`) | proved |
| Theorem 1.8, two exponential lower bounds | `LJ.Exp.defectLower` | proved for all `0 < ℓ ≤ 2a` |
| Theorem 1.8, pressure expansion | `LJ.Exp.pressureExpansion`, `LJ.Exp.uniformPressureExpansion` | proved, including uniformity on compact intervals |
| Theorem 1.8, vibrational limit and maximum | `LJ.Exp.vibrational_reference` | proved for every `β > 0` |
| Theorem 1.8, two-sided exponential defect estimates | `LJ.Exp.exponentialBounds`, `LJ.Exp.defectUpper` | proved for intensity and Palm probability, uniformly in the Gibbs state and chemical potential |
| Theorem 1.8, exponential pressure error | `LJ.Exp.exponentialBounds` | proved on compact intervals above `e` with `max I < μ_{t₊}` |
| Corollary 1.9 | `LJ.Exp.sixFold`, `LJ.Exp.sixFoldUniform` | proved, including uniform convergence on exponentially growing discs |
| Theorem 1.10 | `LJ.Exp.finiteFrozen`, `LJ.Exp.finiteHard`, `LJ.Exp.finitePeriodic` | proved for every size and both frozen ranges, with common constants in `LJ.Exp.Finite.canonical_all` |

Not formalized:

- Remarks 9.5 and 10.1, which say that Theorems 1.6 and 1.7 hold for general exponents with
  unspecified constants (the paper gives no proof beyond a sketch);
- the lemmas of Section 5 on the `q`-dependent certificate (Lemma cheb, Propositions exponents
  and large) in the form of the paper: the proof here is different, see the next section.

## General exponents: how the proof differs from the paper

The paper treats a family of potentials `D_q`, `q > 1`, with separate arguments for `q ≤ 24` and
`q ≥ 24`.  Here a single family is used,

    φ_τ(s) = ∂_τ (e^{-τ s} / M(τ)),   M(τ) = τ Σ_{v ≠ 0} |v|² e^{-τ |v|²},   τ > 0,

and `V m n (a √s) = ∫_0^∞ W(σ) φ_σ(s) dσ` with a positive weight `W` depending on `m`, `n`.  Files:

| Step | Files |
|---|---|
| sharp minorant `P_τ` of `φ_τ` for all `τ > 0`: numerical certificate and its soundness | `LJCheck/{Tau,TauRes}.lean`, `LJ/Cert/{DataT,TauRes,TauCells*,TauEnv}.lean`, `LJ/Num/Tau*.lean` |
| the certified pairs as Fourier pairs, Poisson identities | `LJ/Mix/{Theta,Phi,TauPair}.lean` |
| measurable family with uniform bounds | `LJ/Mix/{Solver,Family}.lean` |
| representation of the potentials, mixture of the minorants | `LJ/Gen/{Rep,Weight,Rad,Mixture,Sharp}.lean` |
| local theorem for all exponents, by monotonicity in the potential | `LJLocal/{Soft*,GenLocal,GenBase}.lean` |
| surface energy: upper bound; lower bound for `n > 3`; lower bound for `n ≤ 3` | `GenUpper.lean`; `GenBase.lean` (`exc_ge_sqrt`); `GenPerim.lean`, `GenReg.lean`, `GenLower.lean`, `GenSurf.lean` |
| sticky discs: limit object, concentration of `W`, Schwartz property, contacts | `LJ/Gen/{Limit,Conc,Schwartz}.lean`, `LJLocal/Sticky.lean` |

Consequences: the minorants of Theorem 1.2 and the function `h_HR` are those of this family, not
those of the paper (both depend on choices, as the paper remarks for `h_HR`); the lower bound of
the surface energy for `n ≤ 3` does not use Lemma hhat but counts the missing neighbours of the
regular points.

## Explicit local constants (Section 7.3)

| Paper | Lean | State |
|---|---|---|
| (N1) `w ≥ 3.497e-6` | `LJ.LocalData.n1`, `LJ.exists_localData` | proved |
| (N2) `w ≥ 4.70 (s-1)²` | `LJ.LocalData.n2` | proved |
| (N3) `v₃`, `M₂`, `M₃` | `V_third`, `tail_M2`, `tail_M3` (`LJLocal/Const.lean`) | proved |
| (N4) `Σ|h| ≤ 442` | `sum_abs_hf_le` (`LJLocal/Const.lean`) | proved |
| packing lemma, explicit constants | `LJLocal/PackingExact.lean` | proved |
| propagation, constants 1.03 and 11 | `good_of_hexagonal` (`LJLocal/HexExact.lean`) | proved |
| `K₁ = 4.01e7` | `cnt_nonhex` (`LJLocal/Count.lean`), `card_nonhexagonal_le` | proved |
| `C(R,ε)` | `cnt_defective` (`LJLocal/Count.lean`) | proved |

`Count.lean` treats free, frozen and periodic configurations at once; the input is an `ExcessSys`
(`LJLocal/Field.lean`).  Instances: free (`Field.lean`) and frozen (`frozenSys`, `Frozen.lean`); the
periodic theorem is deduced from the free one by large blocks.

## Lemmas of Section 9

| Paper | Lean | State |
|---|---|---|
| Lemma compressed | `V_split`, `frozenExcess_split`, `frozenExcess_ge` (`LJLocal/Frozen.lean`) | proved |
| Lemma volume, free / frozen / periodic | `free_volume_le`, `frozen_volume_le` (`VolFlat.lean`), `per_volume_le` (`VolPer.lean`) | proved |
| `C₂(a) ≤ 150`, `C₂(ℓ) ≤ 2400` | `C2_a_le`, `C2_le` (`CanonC2Num.lean`) | proved |
| Lemma lower | `partition_ge` (`CanonLower.lean`), `free_lower`, `frozen_lower`, `per_lower` (`CanonPhi.lean`) | proved |
| Lemma convex | `expect_le`, `tail_le`, `expect_ge` (`CanonAbs.lean`) | proved |

In (b) the perimeter is the one-dimensional Hausdorff measure of the boundary (`HardBox`,
`StatementHard.lean`).  The proof does not use Steiner's formula: the perimeter enters only through
the widths of the container (`Perim.lean`, `HardGeom.lean`), and the boundary sum is taken over
lattice vectors (`HardLat.lean`).

## The theorem on Gibbs states

`LJ.Exp.IsGibbs` in `LJExp/Defs.lean` assumes a probability law on locally finite configurations,
finite normalizing integrals almost surely and the DLR equations in every square. A divergent
exterior attraction gives infinite weight. Theorems `gibbsStationary` and `gibbsTempered` supply
the two extra inputs to the intermediate lemma `LJ.Local.gibbsStates`. `toLocalGibbs` checks
the Boltzmann factors for (12,6) on the event of absolute convergence. The conclusion
`gibbsStatesDLR` keeps the numerical constants and `β ≥ 10^12`, `R > 0`, `0 < ε ≤ a/4`.

| Step | Lean |
|---|---|
| finite second moments | `pair_finite` (`GibbsMoment.lean`), `second_moment`, `pairs_ne_top` (`GibbsSecond.lean`) |
| boundary terms are `O(L^{3/2})` | `attr_small`, `latOut_small` (`GibbsErr.lean`), `windows` (`GibbsLat.lean`) |
| Steps 1, 3 (relative entropy) | `dlr_le`, `mean_le` (`GibbsConf.lean`), `gibbs_core` (`GibbsCore.lean`); direct, without entropy |
| Step 4 | `partG_lower` (`GibbsCore.lean`) |
| inequality (star) | `star` (`GibbsDelta.lean`) |
| density estimates in (c) | `dual` (`GibbsDelta.lean`): comparison with the lattice at a second spacing, instead of (dens1), (dens2) |
| defective points, measurability | `defect_transfer`, `measurable_defect`, `defectDensity_le` (`GibbsDefect.lean`) |

The proof of (c) gives `125 C(R,ε) T` for the density of the defective points.

## General exponents at positive temperature

The following names are in `LJ.Exp` unless qualified. All exponents satisfy `2 < n < m`.

| Result | Proof |
|---|---|
| Superstability, tail summability and exponential count moments | `super_cell`, `super_global`, `summable_iff`, `Tf_ne_top`, `exp_counts` |
| Existence and translations for every `β > 0` | `gibbsExists`, `gibbsStationary` |
| Temperedness and comparison of Gibbs specifications | `Maximal.tempered_of_inv`, `gibbsTempered`, `toLowGibbs` |
| Pressure exists and is convex in `μ` | `LJ.Low.pressureExists` |
| Equation (11.17), all `β, β' > 0`, all `μ, μ'` | `subgrad` in `Subgrad/Main.lean`; `Subgrad.abs_pair_moment` and `rootedEnergy_mean` justify the energy density |
| Defect counts in Borel windows at arbitrary positive spacing | `measurableSet_defectAt`, `defectCount_mean`, `defect_restrict` |
| Estimates uniform over `β ≥ 1`, `\|μ\| ≤ M`, and all states | `uniform_second`, `uniform_pairs`, `uniform_attraction`, `pressure_size`, `pressure_size_shift` |
| Pressure expansion uniform on a compact interval in `(e,∞)` | `Rescale.scaled_convex`, `Rescale.convex_uniform`, `uniformPressureExpansion` |
| Static estimates, all `t ≥ 1` | `Static.interior`, `Rescale.compressed_excess` for `t > 1`, `defect_le_excess` |
| Uniform estimates at `μ = μ_t` in a compact interval above `e` | `grand_excess_le`, `defect_linear`, `defect_power` (intensity at most `C T / ε²`), `density_rate` |
| Midpoint Prékopa–Leindler and its consequences | `Transport.midpoint_haar`, `Transport.upper_tail`, `Transport.penalty_moment` |
| Torus curvature, point moments, bond tails | `Vibration.torus_strong`, `Vibration.point_moment`, `Vibration.torus_inputs`, `Transport.bond_tail` |
| Vibrational limit with error `C M^(-1/3)`, continuity and maximum | `Vibration.fB_limit`, `vibrational_reference` |
| Exponential approximation on a restricted torus and comparison of two cutoffs | `Transport.energy_eq`, `Transport.physical_approximation`, `Transport.cutoff_comparison` |
| Uniform boundedness of `fBeta`, quadratic gap in density, comparison of defect tests | `Reference.bounded`, `Reference.gap`, `Reference.maxima`, `Reference.transfer` |
| Torus trial, labels, removal of periodic interactions and packing into squares | `Trial.retained_mass`, `Trial.unique_labels`, `Trial.move_energy`, `Trial.patch_pressure` |
| Exponential lower bound for the pressure and the eroded square | `trial_lower`, `pressure_ge_pRef`, `trial_square_lower` |
| Finite-square static charge and suppression of high-energy configurations | `Comparison.finite_excess`, `Comparison.reward_cost`, `Comparison.sectors` |
| Centering and summation of labelled classes | `Comparison.exact_change`, `Comparison.class_bound`, `Comparison.word_bound`, `Comparison.restricted_sum` |
| Labelling and word length at an arbitrary class mean (Appendix A) | `Labels.lemma_code`, `Labels.code_config`, `Labels.entropy_cost`, `Labels.slice_decomposition` |
| Area, first variation and deletion of marked sites | `Faces.square_area`, `Faces.area_linear`, `Faces.labelled_comparison`, `Comparison.removal_charge` |
| Barycenter, static cost and reduction at fixed particle count | `Dictionary.Fiber.Facts.kept_log`, `Comparison.mean_cost`, `Comparison.class_price`, `Comparison.matched_test` |
| Pinned torus and exact lattice pieces | `Pinned.point_diff`, `Pinned.uniform_cut`, `Pinned.lattice_upper`, `Pinned.lattice_vibrations` |
| Perturbed torus with explicit hypotheses on the first and second variations | `Pinned.perturbed_cut`, `Pinned.stress_cut` |
| Compression, finite-period response and monotonicity of the limit | `Vibration.compression_bounds`, `Vibration.torus_response`, `Vibration.limit_response` |
| Physical bonds, second differences and removal of the mass | `Deformation.bond_response`, `Deformation.physical_gap`, `Deformation.Intrinsic.intrinsic_gap`, `Atlas.mass_remove` |
| Local lattice coordinates, including the path composition law | `Atlas.move_injective`, `Atlas.reach`, `Atlas.path_independent`, `Atlas.compose` |
| Entropy, covariance and the comparison of centred integrals | `Euclidean.transfer`, `Atlas.compare_uniform`, `Atlas.class_bound` |
| Coupling and mass integration in the local coordinates | `Atlas.chart_gradient`, `Atlas.square_integral`, `Atlas.graph_pressure_wide` |
| First variation, stress and replacement of expectations | `Atlas.periodic_stress`, `Atlas.area_stress`, `Atlas.replace_work` |
| Joint intrinsic error and the retained-site estimate | `Atlas.intrinsic_error`, `Comparison.keptUpper` |
| Three canonical trials and the common finite-period comparison | `Finite.canonical_trials`, `Finite.Exact.wide_class_bound`, `Finite.Exact.alternative`, `Finite.canonical_all` |

For the uniform expansion put `b = β t`, `s = t^((m−n)/n)`. At fixed `b` the logarithm of the
rescaled weight is affine in `s` plus `−2N log(s)/(m−n)`. Convexity and a finite covering upgrade
pointwise convergence to uniform convergence. The static comparison uses the same change of
variables at `s = 1`, `s` and `2s−1`. The area error disappears in the thermodynamic limit.

For the torus, a comparison of independent blocks on a common multiple of two periods gives
the limit, using a point second moment of order `M^(2/3)`. At an exponentially growing period
the probability of a large nearest-neighbor difference is exponentially small. On the remaining
set, summing the first derivatives gives zero for each offset, so the actual interaction can
be used inside the integral with the prescribed range and mass. The resulting estimate is for
displacements with fixed lattice labels.

To prove the pressure lower bound, the trial also restricts the site displacements to order
`M^(2/3)` in scaled variables. The map to particles in a parallelogram has disjoint permuted
images, cancelling the factorial. Across a cut the energy error per site is `O(M^(-d))`,
`d = min(1/3,(n−2)/2)`. Translated parallelograms give the required trial in large squares.

`defect_square` compares a rewarded square of side `L` with a free square of side `L−3`.
The free lower estimate is proved. For the upper estimate, tile the plane with separated
copies of a configuration and compare three compressions. This gives `finite_excess`, with
an explicit collar of width `2^(1/(m−n))`. Comparing `β` with `β/2` then bounds the
high-energy part of the rewarded integral by `exp(−L²)` times the eroded free integral
with the same Poisson prefactor.

For the remaining particle counts Lean chooses `s` so that `r_s (L + collar)² = N`.
The application of the labelling lemma uses the actual Boltzmann barycenter of each class.
The centering inequality allows any linear tilt. The proof bounds the cost of deleting the
marked failures and sums over fixed positions, code words and particle counts.

For a piece of a single triangular lattice, `Pinned.lattice_upper` bounds the tilted log
integral above by `l fBeta + C k (1 + log B)`. Here `B` bounds the diameter in lattice units,
there are at most `B²` sites, `l` are free, and `k ≥ 1` are pinned. The piece can have holes;
every free site must have all lattice offsets of length at most `R/4` present, for a fixed
`R` chosen in the proof. A common translation, rotation or reflection is allowed.
[`lattice_vibrations`](LJExp/Pinned/Price.lean#L47) applies this to exactly embedded retained
means. `Comparison.matched_area` controls the occupied area and the strain after deletion;
`Comparison.vibrations_of_area` absorbs a bounded nonnegative coefficient of the area correction.

**General deformed means.** [Comparison.keptUpper](LJExp/Crystallization.lean#L22)
proves [KeptUpper](LJExp/Comparison/Vibration.lean#L21). For matched counts and
`L = exp(α β)` it bounds the infimum over linear tilts of the log integral
[`keptTilt`](LJExp/Comparison/Kept.lean#L38) by
`l fBeta + J log(2L) (k + strain) + J L`, with `l` free and `k` fixed sites.
Lean states the estimate in exponential form, with arbitrarily small slack.
The second marking tolerance is chosen before the deletion radius. The argument
allows holes and local frames which need not extend to one lattice.

1. A flag is a site with one of six directions. Permutations of the flags implement
   steps. Away from pinned sites these steps give injective lattice charts.
   The physical interaction uses the actual mean separation of every pair.
   An entropy estimate for an optimal coupling transfers its centred free energy
   to the graph in local coordinates, retaining the signed first variation.
2. [Graph pressure](LJExp/Atlas/Pressure/Main.lean) compares the resulting free energy
   to that of a torus. In each deep square the coupled fields have bounded expected
   total squared gradient of their difference on the inner square. Projections
   onto dyadic block averages control the trace difference as a function of mass.
   Averaging over translated squares bounds the loss when the scale doubles by
   a term proportional to the number of pins. Integrating and summing gives a
   logarithmic factor in the period.
3. [Replacement of the first variation](LJExp/Atlas/Replacement/Main.lean) uses
   a separate coupling in each square. The local frame comes from the sum of
   the six spokes rotated back through their ideal angles. Reversal of oriented
   edges cancels the linear angular term. Summing by lattice offset gives the
   scalar dilation and hence the signed area correction.
4. [The joint error bound](LJExp/Atlas/Main.lean) controls the sum of both errors
   by `C (k + strain) (1 + log M)`. For the pressure proof, `M = 100 (⌈L⌉⁶ + 1)`
   makes the `M^(-1/3)` convergence rate sufficient. Density matching absorbs
   the area correction. `Comparison.of_vibration` now gives the exponential
   estimates. The pressure expansion has its own proof by rescaling and convexity.

**Orientation.** `Six.measurable_mark` and `Six.product_integrable` concern the mark with the
specified tie rule. `sixfold_polynomial` bounds the loss of the real part of the correlation by
`C ((1+|y|)² + q⁻²) / β` for `0 < q ≤ 10⁻⁵`. For every `0 < α < 1/2`, `sixfold_polynomial_uniform`
gives convergence of the complex correlation to one uniformly for `|y| ≤ β^α` and
`β^(-α) ≤ q ≤ 10⁻⁵`. For fixed sufficiently small `q`, `sixFold` uses `defectUpper`
to prove the displayed estimate of Corollary 1.9. `sixFoldUniform` gives convergence
of the complex correlation uniformly in the state, the chemical potential and
`|y| ≤ exp(d β)` for some `d > 0`.

**Finite systems.** [Finite.canonical_all](LJExp/Crystallization.lean) chooses
`α`, `C` and `β₀` before `β`, the density, particle number, container, periods and
frozen spacing. Write `B = ⌊exp(α β)⌋`. The three bounds on expected fractions are:

| Ensemble | Bound |
|---|---|
| Hard walls | `C b_n(min(B,√N))`, uniformly for `0 < ρ ≤ r₁` |
| Periodic | `C b_n(min(B,max(1,w_Γ)))`, including thin tori |
| Frozen | `C (b_n(u) + u² b(S)/N + h_Λ/N)` for `1 ≤ u ≤ B`, and `C (b_n(u) + u² b(S)/N)` for `1 ≤ u ≤ ⌊exp(α √β)⌋` |

`Finite.canonical_trials` supplies the three lower bounds. The upper comparisons
include convex intersections with a square, frozen particles outside the mobile
domain, and periodic self-images. For hard walls below the critical density,
`Finite.Exact.expanded_core_ratio` uses a matching density or a zero of the
finite-period pressure. This requires comparison also for `1−η ≤ t ≤ 1`.
`Finite.Exact.alternative` shows that any failure would give a strict excess in
the two intrinsic errors at arbitrarily large periods. `Atlas.intrinsic_error`
on the extended interval rules out this possibility. The sublevel-volume
criteria in `Finite/SharpMain.lean` are an independent reduction.

**Additional size estimates.** In `LJ.Exp.Finite`, `frozen_linear` and `periodic_linear`
give `C/β` at all sizes and `exp(−r β)` for `N ≤ α β`. The hard-wall estimate
`hard_linear` gives `C (b_n(√N) + 1/β)`. A symmetric disc trial cancels the first
variation and matches the volume estimate at order `N log β`.
Put `d = β^(1/(n-2))` for `2 < n < 3`, `d = β(1 + log β)` for `n = 3`, and `d = β` for `n > 3`.
Then `b_n(d) ≥ 1/β` (`linearRadius_spec`). The following are unconditional:

| Proof | Range in which the geometric error of Theorem 1.10 suffices |
|---|---|
| `frozen_linear_size` | `N ≤ β d² b(S)` or `N ≤ (β d²)²`, all `u ≥ 1`, without an incomplete-cell term |
| `hard_linear_size` | all `1 ≤ u ≤ min(√N,d)`, in particular the stated error if `√N ≤ d` |
| `periodic_linear_size` | all `1 ≤ u ≤ d`, in particular the stated error if `w_Γ ≤ d` |

### Conventions checked against the paper

- The orthogonal map in `Gen.Regular` can have either determinant. Composing with a reflection of the triangular lattice and relabelling the sites gives a rotation with the same errors.
- `fB` uses `B = k+1`, `M = 100 B`, the mass `1/B` and `0 < |v| ≤ M/4`. `κ` denotes the cutoff parameter. The defect test uses a separate tolerance `ε`. For a given smooth cutoff and `t₊`, Lean first chooses the upper bound for `κ`, then the upper bound for `η`. The compact chemical potential interval and `R, ε > 0` precede the exponential constants.
- `ExponentialBounds` tests every maximizing spacing and the zero-temperature spacing. It writes the Palm bounds after multiplication by the intensity `ρ`. Indeed, `0 < ρ_u ≤ C exp(−c β) ρ` rules out `ρ = 0`, and `c exp(−C β) ρ ≤ ρ_u < ∞` rules out `ρ = ∞`.
- `SixFold` evaluates the mark at `ℓ y`, with lexicographic ties. The six oriented cross products specify the cyclic order for sufficiently small `q`: the six positive turns are close to `π/3` and sum to `2π`.
- `FiniteFrozen` uses Borel mobile domains, closed Voronoi cells modulo area zero, and counts defects of the mobile particles in the full configuration. Only the shorter range omits the incomplete-cell term for every domain. `FiniteHard` uses the perimeter bound from `HardBox`; `FinitePeriodic` counts the full periodic lift. `bn` distinguishes `n < 3`, `n = 3` and `n > 3`. The joint proof takes the same positive exponent for the two frozen ranges.

### Source and checks

`LJLow/` comes from *Two-dimensional Lennard-Jones crystals at low temperature* by the same authors.
The finite-dimensional coupling arguments in `LJExp/Euclidean/Couple/` adapt the authors'
formalization of orientational order to the present displacement fields.
`LJExp/Maximal.lean` adapts its `GinJ` argument to the present grid counts. `Audit.lean` checks
the main statement types. `AuditLibrary.lean` checks every declaration in the imported project
modules against the three standard axioms and the exact list of 36 original certificate axioms.
