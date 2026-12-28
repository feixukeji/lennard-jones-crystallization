import LJ
import LJLocal
import LJExp
import LJCheck

/-!
`lake env lean AuditLibrary.lean` checks the transitive axioms of every
project declaration, including private and generated ones. Set
`LJ_AUDIT_VERBOSE=1` for one line per declaration.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let core := [`propext, `Classical.choice, `Quot.sound]
  let checks := [
    `LJCert.block_ok, `LJCert.cells0A, `LJCert.cells0B, `LJCert.cells0C,
    `LJCert.cells1A, `LJCert.cells1B, `LJCert.cells1C, `LJCert.local_ok,
    `LJCert.origin_ok, `LJCert.p_ok, `LJCert.quad_ok, `LJCert.res_ok, `LJCert.tail_ok,
    `LJCert.pureCells0A, `LJCert.pureCells0B, `LJCert.pureCells0C,
    `LJCert.pureCells1A, `LJCert.pureCells1B, `LJCert.pureCells1C,
    `LJCert.pureRes_ok, `LJCert.pureOrigin_ok, `LJCert.pureP_ok, `LJCert.pureTail_ok,
    `LJCert.tauCells0, `LJCert.tauCells1, `LJCert.tauCells2, `LJCert.tauCells3,
    `LJCert.tauCells4, `LJCert.tauCells5, `LJCert.tauCells6, `LJCert.tauCells7,
    `LJCert.tauCells8, `LJCert.tauOrigin_ok, `LJCert.tauRes_ok, `LJCert.tauTail_ok,
    `LJCheck.zetaSix_ok]
  let allowed := checks.map (· ++ `_native.native_decide.ax_1_1)
  let env := (← getEnv).setExporting false
  let verbose := (← IO.getEnv "LJ_AUDIT_VERBOSE") == some "1"
  let mut modules : NameSet := {}
  let mut seen : NameSet := {}
  let mut count := 0
  let mut thms := 0
  let mut ordinary := 0
  let mut largest := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless [`LJ, `LJLocal, `LJCheck, `LJLow, `LJExp, `OAI].any (·.isPrefixOf mod) do
      continue
    modules := modules.insert mod
    count := count + 1
    if info.isTheorem then thms := thms + 1
    if let .axiomInfo _ := info then
      unless (`LJ.Cert).isPrefixOf mod && allowed.contains name do
        throwError "Unexpected axiom {name} in {mod}"
    let deps ← collectAxioms name
    if verbose then IO.println s!"{mod}\t{name}\t{deps}"
    let mut certs := 0
    for dep in deps do
      if core.contains dep then continue
      unless allowed.contains dep do
        throwError "{mod}: {name} depends on unexpected axiom {dep}"
      seen := seen.insert dep
      certs := certs + 1
    if certs == 0 then ordinary := ordinary + 1
    if info.isTheorem then largest := max largest certs
  unless seen.toArray.size == 36 do
    throwError "Expected 36 inherited certificates, found {seen.toArray.size}"
  IO.println s!"Declarations: {count}; theorems: {thms}; modules with declarations: {modules.toArray.size}"
  IO.println s!"Core only: {ordinary}; with certificates: {count - ordinary}"
  IO.println s!"Certificate axioms: {seen.toArray.size}; maximum per theorem: {largest}"
  for name in seen.toArray.qsort Name.lt do IO.println s!"Certificate: {name}"
