import LJ
import LJLocal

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
