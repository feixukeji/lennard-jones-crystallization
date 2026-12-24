import LJ.Unconditional
import LJLocal.Unconditional

/-! Axiom audit: `lake env lean Audit.lean`.

The first block lists statements proved by ordinary kernel-checked proofs: each must depend only
on `propext`, `Classical.choice`, `Quot.sound`.  The second block lists the unconditional
theorems: those which use the numerical certificate depend in addition on the `native_decide`
axioms of the files `LJ/Cert/*.lean`. -/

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

#print axioms LJ.certificate
#print axioms LJ.energyBound
#print axioms LJ.periodicUniqueness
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
