-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveAudit

open Lean

private def inventory (r : ViveAudit.Report) : Json :=
  let info := [
    ("modules", toJson r.spec.modules),
    ("declarations", toJson r.spec.declarations),
    ("theorems", toJson r.spec.theorems),
    ("transitive_axioms", toJson r.axioms),
    ("kernel_declarations", toJson r.replayed)]
  if r.core.modules.isEmpty then Json.mkObj info
  else Json.mkObj (("core",toJson r.core) :: info)

/-- Audit the umbrella module, optionally including every Core library module.
    The process loads the declarations as data, without project initializers. -/
def auditProject (coreDir : Option System.FilePath := none) : IO Json := do
  let modules ← match coreDir with
    | some dir => ViveAudit.coreModules dir
    | none => pure #[]
  let env ← ViveAudit.load (modules.push {module := `ViveProofs})
  return inventory (← ViveAudit.inspect env (if coreDir.isSome then .both else .spec))

private def auditModules (roots : List String) : IO Json := do
  let modules := roots.toArray.map fun n => {module := n.toName : Import}
  let mut core := false
  let mut spec := false
  for m in modules do
    if (`Vive).isPrefixOf m.module then core := true
    else if (`ViveProofs).isPrefixOf m.module then spec := true
    else throw <| IO.userError s!"expected a Vive or ViveProofs module, got {m.module}"
  let scope : ViveAudit.Scope := if core && spec then .both else if core then .core else .spec
  return inventory (← ViveAudit.inspectModules (← ViveAudit.load modules) scope)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let report ← match args with
    | [] => auditProject
    | ["--module"] => throw <| IO.userError "expected at least one module name"
    | "--module" :: roots => auditModules roots
    | [dir] => auditProject (some (System.FilePath.mk dir))
    | _ => throw <| IO.userError "usage: proofAudit [core-directory | --module NAME...]"
  IO.println report.compress
