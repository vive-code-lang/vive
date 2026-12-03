-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Lake.Config.Glob

open Lean Elab Command

/-- Match the Vive.* source glob built by the Core library. -/
private def coreModules (root : System.FilePath) : IO (Array Import) := do
  let scan : StateT (Array Import) IO Unit :=
    (Lake.Glob.andSubmodules `Vive).forEachModuleIn root fun name =>
      modify (·.push {module := name})
  return (← scan.run #[]).2

/-- Include private helpers by their defining module, and public Vive
    declarations from any other imported module by their namespace. -/
private def belongs (env : Environment) (name : Name) : Bool :=
  (`Vive).isPrefixOf name || (env.getModuleIdxFor? name).any fun idx =>
    (`Vive).isPrefixOf env.header.moduleNames[idx]!

run_cmd
  let root := (System.FilePath.mk (← getFileName)).parent.getD "."
  let modules ← coreModules root
  let env ← importModules modules {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut count := 0
  let mut theorems := 0
  for (name, decl) in env.constants.toList do
    if decl.isUnsafe || !belongs env name then continue
    count := count + 1
    if decl.isTheorem && (`Vive).isPrefixOf name then theorems := theorems + 1
    let (_, next) := ((CollectAxioms.collect name).run env).run state
    state := next
    for ax in state.axioms do
      unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
  if theorems == 0 then throwError "no Vive theorems imported"
  logInfo m!"Audited {count} declarations across {modules.size} Core modules."
  logInfo m!"{theorems} public theorem declarations checked; axioms: {state.axioms}"
