import LJExp.Finite.PeriodicCut
import LJExp.Finite.Conditioning
import LJExp.Finite.Reward

/-!
# Theorem 1.10: proved ranges and outstanding comparisons

`frozen_uniform`, `hard_uniform`, `periodic_uniform` hold for every size,
with the additional thermal scale `(1 + log β) / β`. `frozen_size`,
`hard_size`, `periodic_size` give the paper's right-hand sides on explicit
size ranges, using the three distinct branches of `bn`.

`cut`, `absolute_exterior`, `strip_card`, `strip_mobile`, `ideal_pairs`,
`mobile_pairs` and `conditioned_piece` address the geometric and scale
estimates in Section 12. `hard_cut`, `frozen_cut` and `periodic_cut` bound
the mean loss of mobile attraction on a translated grid. `Comparison.of_reward` allows the two inputs to
the canonical comparison to be supplied by partition functions.

The three estimates in `Reduction` for errors smaller than the thermal
scale are still needed for the unrestricted result.
-/

namespace LJ.Exp.Finite

/-- Assembly only. Each remaining hypothesis is explicit. -/
theorem of_estimates (hf : FrozenEstimates) (hh : HardEstimates) (hp : PeriodicEstimates) :
    FiniteFrozen ∧ FiniteHard ∧ FinitePeriodic :=
  ⟨finiteFrozen_of_estimates hf, finiteHard_of_estimates hh, finitePeriodic_of_estimates hp⟩

end LJ.Exp.Finite
