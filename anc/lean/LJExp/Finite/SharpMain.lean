import LJExp.Finite.Main
import LJExp.Finite.SharpRange
import LJExp.Finite.MatchedLinear
import LJExp.Finite.LevelReduction
import LJExp.Finite.GeometricVolumes

/-!
# Theorem 1.10: uniform thermal error `C / β`

This entry point extends `LJExp.Finite.Main`.

* `hard_linear`, `periodic_linear`, `frozen_linear`: all positive particle
  numbers and real exponents `2 < n < m`. The hard-wall bound includes
  `bn n √N`. The other two bounds are exponentially small for `N ≤ α β`.
* `hard_linear_size`, `periodic_linear_size`, `frozen_linear_size`:
  geometric estimates without a thermal summand on explicit size ranges.
* `hard_comparison`, `periodic_comparison`, `frozen_comparison`: two
  temperatures and a positive reward. The three `*_matched_linear`
  theorems use a common bulk energy at each prescribed spacing.
* `TwoTemps.count_tail`, `TwoTemps.tail_relative`: suppression of the
  large-count and high-energy contributions even with a reward.
* `hard_volumes`, `periodic_volumes`, `frozen_volumes`: ratios of sublevel
  volumes at cost `exp (C N)`. For `r ≤ 3 D N E` the static estimate
  `TwoTemps.volume_inclusion` gives the comparison with factor one.

Two alternative criteria are recorded below. `of_core` uses restricted
integrals; `of_levels` uses volumes with the factor `exp (D s N E)` on
`3 D N E < r ≤ δ N / s`. The direct proof in `LJExp.Crystallization`
works by comparison of the vibrational free energies.
-/

namespace LJ.Exp.Finite

theorem of_core (hf : FrozenCore) (hh : HardCore) (hp : PeriodicCore) :
    FiniteFrozen ∧ FiniteHard ∧ FinitePeriodic :=
  ⟨finiteFrozen_of_core hf, finiteHard_of_core hh, finitePeriodic_of_core hp⟩

theorem of_levels (hf : FrozenLevels) (hh : HardLevels) (hp : PeriodicLevels) :
    FiniteFrozen ∧ FiniteHard ∧ FinitePeriodic :=
  of_core (frozenCore_of_levels hf) (hardCore_of_levels hh) (periodicCore_of_levels hp)

end LJ.Exp.Finite
