import LJ
import LJLocal
import LJExp

/-! Axiom audit: `lake env lean Audit.lean`.

The first block lists statements proved by ordinary kernel-checked proofs: each must depend only
on `propext`, `Classical.choice`, `Quot.sound`.  The second and third blocks list the unconditional
theorems for the potential `(12, 6)` and for all real exponents `2 < n < m`: those which use a
numerical certificate depend in addition on the `native_decide` axioms of the files
`LJ/Cert/*.lean`. -/

#print axioms LJCheck.certificate_of_checks
#print axioms LJ.energyBound_of_certificate
#print axioms LJ.periodicUniqueness_of_certificate
#print axioms LJ.sys_bijective_of_finite_block
#print axioms LJ.auxData_of_certificate
#print axioms LJ.poisson_lattice
#print axioms LJ.summable_zetaA2
#print axioms LJ.summable_eTri
#print axioms LJ.summable_periodic_energy
#print axioms LJ.Local.localOrder_of_certificate
#print axioms LJ.Local.surfaceEnergy_of_certificate
#print axioms LJ.Local.hardWallGibbs_of_certificate
#print axioms LJ.Local.periodicGibbs_of_certificate
#print axioms LJ.Local.nonhex_le
#print axioms LJ.Local.volume_bound
#print axioms LJ.Local.second_moment
#print axioms LJ.Gen.spacingFacts

-- the potential `(12, 6)`
#print axioms LJ.certificate
#print axioms LJ.energyBound
#print axioms LJ.periodicUniqueness
#print axioms LJ.sharpMinorant
#print axioms LJ.pureMinorant
#print axioms LJ.exists_localData
#print axioms LJ.Local.certificateQuad
#print axioms LJ.Local.localOrder
#print axioms LJ.Local.smallExcess
#print axioms LJ.Local.groundStates
#print axioms LJ.Local.surfaceEnergy
#print axioms LJ.Local.hardWallGibbs
#print axioms LJ.Local.infiniteConfigurations
#print axioms LJ.Local.localOrderPeriodic
#print axioms LJ.Local.periodicGibbs
#print axioms LJ.Local.matchedOfGood
#print axioms LJ.Local.hardWall_exists
#print axioms LJ.Local.exists_near_minimiser
#print axioms LJ.Local.localOrderExplicit
#print axioms LJ.Local.localOrderPeriodicExplicit
#print axioms LJ.Local.localOrderFrozenExplicit
#print axioms LJ.Local.surfaceEnergyExplicit
#print axioms LJ.Local.canonicalFrozen
#print axioms LJ.Local.canonicalHardWall
#print axioms LJ.Local.canonicalPeriodic
#print axioms LJ.Local.defectsLower
#print axioms LJ.Local.frozenFree
#print axioms LJ.Local.hardWallFree
#print axioms LJ.Local.stationaryGround
#print axioms LJ.Local.gibbsStates
#print axioms LJ.Local.numericalValues

-- all real exponents `2 < n < m`
#print axioms LJ.Gen.sharpMinorants
#print axioms LJ.Gen.groundStates
#print axioms LJ.Gen.periodicGround
#print axioms LJ.Gen.stationaryGround
#print axioms LJ.Gen.localOrder
#print axioms LJ.Gen.surfaceEnergy
#print axioms LJ.Gen.infiniteConfigurations
#print axioms LJ.Gen.pureMinorants
#print axioms LJ.Gen.stickyLimit
#print axioms LJ.Gen.stickyMinorant
#print axioms LJ.Gen.stickyContacts

-- each theorem has exactly the type given in the statement files
example : LJ.SharpMinorant := LJ.sharpMinorant
example : LJ.PureMinorant := LJ.pureMinorant
example : LJ.Local.LocalOrderExplicit := LJ.Local.localOrderExplicit
example : LJ.Local.LocalOrderPeriodicExplicit := LJ.Local.localOrderPeriodicExplicit
example : LJ.Local.LocalOrderFrozenExplicit := LJ.Local.localOrderFrozenExplicit
example : LJ.Local.SurfaceEnergyExplicit := LJ.Local.surfaceEnergyExplicit
example : LJ.Local.CanonicalFrozen := LJ.Local.canonicalFrozen
example : LJ.Local.CanonicalHardWall := LJ.Local.canonicalHardWall
example : LJ.Local.CanonicalPeriodic := LJ.Local.canonicalPeriodic
example : LJ.Local.DefectsLower := LJ.Local.defectsLower
example : LJ.Local.FrozenFree := LJ.Local.frozenFree
example : LJ.Local.HardWallFree := LJ.Local.hardWallFree
example : LJ.Local.StationaryGround := LJ.Local.stationaryGround
example : LJ.Local.GibbsStates := LJ.Local.gibbsStates
example : LJ.Local.NumericalValues := LJ.Local.numericalValues
example : LJ.Gen.SpacingFacts := LJ.Gen.spacingFacts
example : LJ.Gen.SharpMinorants := LJ.Gen.sharpMinorants
example : LJ.Gen.GroundStates := LJ.Gen.groundStates
example : LJ.Gen.PeriodicGround := LJ.Gen.periodicGround
example : LJ.Gen.StationaryGround := LJ.Gen.stationaryGround
example : LJ.Gen.LocalOrder := LJ.Gen.localOrder
example : LJ.Gen.SurfaceEnergy := LJ.Gen.surfaceEnergy
example : LJ.Gen.InfiniteConfigurations := LJ.Gen.infiniteConfigurations
example : LJ.Gen.PureMinorants := LJ.Gen.pureMinorants
example : LJ.Gen.StickyLimit := LJ.Gen.stickyLimit
example : LJ.Gen.StickyMinorant := LJ.Gen.stickyMinorant
example : LJ.Gen.StickyContacts := LJ.Gen.stickyContacts

#check @LJ.energyBound
#check @LJ.periodicUniqueness
#check @LJ.Local.localOrder
#check @LJ.Local.smallExcess
#check @LJ.Local.groundStates
#check @LJ.Local.surfaceEnergy
#check @LJ.Local.hardWallGibbs
#check @LJ.Local.infiniteConfigurations
#check @LJ.Local.localOrderPeriodic
#check @LJ.Local.periodicGibbs

-- Gibbs states, pressure and defect counts
example : LJ.Exp.GibbsStatesDLR := LJ.Exp.gibbsStatesDLR
example : LJ.Exp.GibbsStationary := LJ.Exp.gibbsStationary
example : LJ.Exp.GibbsExists := LJ.Exp.gibbsExists
example : LJ.LowStatement.PressureExists := LJ.Low.pressureExists
example : LJ.Exp.DefectLower := LJ.Exp.defectLower
example : LJ.Exp.PressureExpansion := LJ.Exp.pressureExpansion
example : LJ.Exp.UniformPressureExpansion := LJ.Exp.uniformPressureExpansion
example : LJ.Exp.Comparison.KeptUpper := LJ.Exp.Comparison.keptUpper
example : LJ.Exp.ExponentialBounds := LJ.Exp.exponentialBounds
example : LJ.Exp.DefectUpper := LJ.Exp.defectUpper
example : LJ.Exp.SixFold := LJ.Exp.sixFold
example : LJ.Exp.FiniteHard := LJ.Exp.finiteHard
example : LJ.Exp.FinitePeriodic := LJ.Exp.finitePeriodic
example : LJ.Exp.FiniteFrozen := LJ.Exp.finiteFrozen
#check @LJ.Exp.sixFoldUniform
#check @LJ.Exp.Finite.canonical_all
#print axioms LJ.Exp.Vibration.torus_response
#print axioms LJ.Exp.Deformation.deformed_vibrations
#print axioms LJ.Exp.Euclidean.transfer
#print axioms LJ.Exp.Atlas.chart_gradient
#print axioms LJ.Exp.Atlas.graph_pressure_wide
#print axioms LJ.Exp.Atlas.replace_work
#print axioms LJ.Exp.Atlas.intrinsic_error
#print axioms LJ.Exp.Atlas.class_bound
#print axioms LJ.Exp.Comparison.keptUpper
#print axioms LJ.Exp.exponentialBounds
#print axioms LJ.Exp.defectUpper
#print axioms LJ.Exp.sixFold
#print axioms LJ.Exp.sixFoldUniform
#print axioms LJ.Exp.Finite.canonical_all
#print axioms LJ.Exp.finiteHard
#print axioms LJ.Exp.finitePeriodic
#print axioms LJ.Exp.finiteFrozen
#check @LJ.Exp.subgrad
#print axioms LJ.Exp.gibbsStatesDLR
#print axioms LJ.Exp.gibbsStationary
#print axioms LJ.Exp.gibbsTempered
#print axioms LJ.Exp.gibbsExists
#print axioms LJ.Low.pressureExists
#print axioms LJ.Exp.subgrad
#print axioms LJ.Exp.defectLower
#print axioms LJ.Exp.pressureExpansion
#print axioms LJ.Exp.uniformPressureExpansion
#print axioms LJ.Exp.density_lower
#print axioms LJ.Exp.defect_square
#print axioms LJ.Exp.pressure_size
#print axioms LJ.Exp.defect_le_excess
#print axioms LJ.Exp.grand_excess_le
#print axioms LJ.Exp.defect_linear
#print axioms LJ.Exp.density_rate
#print axioms LJ.Exp.defect_power
#print axioms LJ.Exp.Transport.midpoint_haar
#print axioms LJ.Exp.Transport.penalty_moment
#print axioms LJ.Exp.Transport.bond_tail
#print axioms LJ.Exp.Transport.log_restriction
#print axioms LJ.Exp.Transport.energy_eq
#print axioms LJ.Exp.Transport.physical_approximation
#print axioms LJ.Exp.Transport.cutoff_comparison
#print axioms LJ.Exp.Vibration.torus_strong
#print axioms LJ.Exp.Vibration.fB_limit
#print axioms LJ.Exp.vibrational_reference
#print axioms LJ.Exp.vibration
#print axioms LJ.Exp.Vibration.torus_inputs
#print axioms LJ.Exp.Reference.bounded
#print axioms LJ.Exp.Reference.gap
#print axioms LJ.Exp.Reference.maxima
#print axioms LJ.Exp.Reference.transfer
#print axioms LJ.Exp.reference_linear
#print axioms LJ.Exp.trial_lower
#print axioms LJ.Exp.pressure_ge_pRef
#print axioms LJ.Exp.trial_square_lower
#print axioms LJ.Exp.Comparison.finite_excess
#print axioms LJ.Exp.Comparison.strain_free
#print axioms LJ.Exp.Comparison.charge_uniform
#print axioms LJ.Exp.Comparison.mean_cost
#print axioms LJ.Exp.Comparison.matched_test
#print axioms LJ.Exp.Comparison.matched_energy
#print axioms LJ.Exp.Comparison.removal_charge
#print axioms LJ.Exp.Dictionary.Fiber.Facts.kept_log
#print axioms LJ.Exp.Comparison.class_price
#print axioms LJ.Exp.Dictionary.matched_slices
#print axioms LJ.Exp.Comparison.sectors
#print axioms LJ.Exp.Comparison.class_bound
#print axioms LJ.Exp.Comparison.class_integral
#print axioms LJ.Exp.Comparison.restricted_sum
#print axioms LJ.Exp.Labels.lemma_code
#print axioms LJ.Exp.Labels.code_config
#print axioms LJ.Exp.Labels.slice_decomposition
#print axioms LJ.Exp.Labels.entropy_cost
#print axioms LJ.Exp.Labels.trim_strain
#print axioms LJ.Exp.Faces.square_area
#print axioms LJ.Exp.Faces.area_linear
#print axioms LJ.Exp.Faces.radial_coefficient
#print axioms LJ.Exp.Faces.labelled_comparison
#print axioms LJ.Exp.Comparison.matched_area
#print axioms LJ.Exp.Comparison.vibrations_of_area
#print axioms LJ.Exp.Pinned.point_diff
#print axioms LJ.Exp.Pinned.uniform_cut
#print axioms LJ.Exp.Pinned.lattice_upper
#print axioms LJ.Exp.Pinned.lattice_vibrations
#print axioms LJ.Exp.Pinned.perturbed_cut
#print axioms LJ.Exp.Pinned.stress_cut
#print axioms LJ.Exp.Six.measurable_mark
#print axioms LJ.Exp.sixfold_polynomial
#print axioms LJ.Exp.sixfold_polynomial_uniform
#print axioms LJ.Exp.Finite.frozen_uniform
#print axioms LJ.Exp.Finite.hard_uniform
#print axioms LJ.Exp.Finite.periodic_uniform
#print axioms LJ.Exp.Finite.frozen_size
#print axioms LJ.Exp.Finite.hard_size
#print axioms LJ.Exp.Finite.periodic_size
#print axioms LJ.Exp.Finite.frozen_linear
#print axioms LJ.Exp.Finite.hard_linear
#print axioms LJ.Exp.Finite.periodic_linear
#print axioms LJ.Exp.Finite.frozen_linear_size
#print axioms LJ.Exp.Finite.hard_linear_size
#print axioms LJ.Exp.Finite.periodic_linear_size
-- The following implications check the finite-volume reductions only.
example : LJ.Exp.Comparison.FiniteDefectUpper → LJ.Exp.DefectUpper :=
  LJ.Exp.Comparison.defectUpper
example : LJ.Exp.Comparison.FiniteExponentialBounds → LJ.Exp.ExponentialBounds :=
  LJ.Exp.Comparison.exponentialBounds
#print axioms LJ.Exp.Comparison.defectUpper
#print axioms LJ.Exp.Comparison.exponentialBounds
example : LJ.Exp.Vibration.ReferenceBoxes → LJ.Exp.ExponentialBounds :=
  LJ.Exp.Vibration.exponentialBounds_of_boxes
#print axioms LJ.Exp.Vibration.exponentialBounds_of_boxes
example : LJ.Exp.Comparison.LabelledUpper →
    LJ.Exp.ExponentialBounds ∧ LJ.Exp.DefectUpper ∧ LJ.Exp.SixFold := LJ.Exp.Comparison.of_labels
#print axioms LJ.Exp.Comparison.of_labels
example : LJ.Exp.Comparison.KeptUpper →
    LJ.Exp.ExponentialBounds ∧ LJ.Exp.DefectUpper ∧ LJ.Exp.SixFold := LJ.Exp.Comparison.of_vibration
#print axioms LJ.Exp.Comparison.of_vibration
#print axioms LJ.Exp.Comparison.matched_of_vibration
#print axioms LJ.Exp.Comparison.exponential_of_matched
#print axioms LJ.Exp.ExponentialBounds.defects
example : LJ.Exp.DefectUpper → LJ.Exp.SixFold := LJ.Exp.sixfold_of_defectUpper
#print axioms LJ.Exp.sixfold_of_defectUpper
#print axioms LJ.Exp.SixFold.uniform
example : LJ.Exp.Finite.FrozenEstimates → LJ.Exp.Finite.HardEstimates →
    LJ.Exp.Finite.PeriodicEstimates →
    LJ.Exp.FiniteFrozen ∧ LJ.Exp.FiniteHard ∧ LJ.Exp.FinitePeriodic :=
  LJ.Exp.Finite.of_estimates
#print axioms LJ.Exp.Finite.of_estimates
example : LJ.Exp.Finite.FrozenLevels → LJ.Exp.Finite.HardLevels → LJ.Exp.Finite.PeriodicLevels →
    LJ.Exp.FiniteFrozen ∧ LJ.Exp.FiniteHard ∧ LJ.Exp.FinitePeriodic :=
  LJ.Exp.Finite.of_levels
#print axioms LJ.Exp.Finite.of_levels
