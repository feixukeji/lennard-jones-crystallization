# The paper and the formalization, statement by statement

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
| Thm Gibbs (a)–(c), for translation invariant tempered Gibbs states | `LJ.Local.gibbsStates` (`LJLocal/Gibbs.lean`) | proved; translation invariance is a hypothesis |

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

`GibbsStates` (`LJLocal/StatementGibbs.lean`) is stated for tempered Gibbs states (DLR equations for
all squares, tempered in the sense of Ruelle) which are translation invariant.  In the paper,
translation invariance is quoted from Richthammer; here it is the hypothesis `Stationary P`.
Ruelle's bounds for the correlation functions, also quoted in the paper, are not assumed: what is
needed (finite second moments) is `second_moment`.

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

## Checks

- `lake build` from an empty build folder with prebuilt Mathlib: passed, 18 minutes on four cores.
- `Audit.lean`: 59 theorems, no `sorryAx`; besides the three standard axioms there are 36
  `native_decide` axioms in all, at most 25 for one theorem.  The file also checks that the theorems
  have exactly the types defined in the statement files.
- The sources contain no `sorry`, `axiom`, `implemented_by`, `unsafe` or `extern`.
