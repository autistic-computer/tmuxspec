import Lean
import Tmuxspec

open Lean Elab Command

private structure AuditCounts where
  theorems : Nat := 0
  definitions : Nat := 0
  propext : Nat := 0
  choice : Nat := 0
  quot : Nat := 0
  none : Nat := 0

private def auditParts : List String := ["Layout", "Parse", "Find", "Options"]

private def auditPart (moduleName : Name) : String :=
  (auditParts.find? fun part => (Name.str `Tmuxspec part).isPrefixOf moduleName).getD "other"

private def audit : CommandElabM Unit := do
  let env ← getEnv
  let mut counts : Std.HashMap String AuditCounts := {}
  let mut passed := true
  for (name, info) in env.constants.toList do
    unless (`Tmuxspec).isPrefixOf (privateToUserName name) do continue
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[moduleIdx.toNat]!
    unless (`Tmuxspec).isPrefixOf moduleName do continue
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless axiomName == `propext || axiomName == `Classical.choice || axiomName == `Quot.sound do
        logError m!"{name} depends on forbidden axiom {axiomName}"
        passed := false
    let part := auditPart moduleName
    let count := counts.getD part {}
    if info.isTheorem then
      counts := counts.insert part { count with
        theorems := count.theorems + 1
        propext := count.propext + (axioms.contains `propext).toNat
        choice := count.choice + (axioms.contains `Classical.choice).toNat
        quot := count.quot + (axioms.contains `Quot.sound).toNat
        none := count.none + axioms.isEmpty.toNat }
    else if info.isDefinition then
      counts := counts.insert part { count with definitions := count.definitions + 1 }
  if passed then
    let lines := (auditParts ++ ["other"]).map fun part =>
      let count := counts.getD part {}
      s!"audit {part} theorems={count.theorems} definitions={count.definitions}" ++
        s!" propext={count.propext} choice={count.choice} quot={count.quot} none={count.none}"
    logInfo m!"Axiom audit\n{String.intercalate "\n" lines}"

run_cmd audit
