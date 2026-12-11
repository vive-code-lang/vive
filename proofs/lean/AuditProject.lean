-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveAudit

open Lean

private def replay (modules : Array Import) (scope : ViveAudit.Scope) : IO Json := do
  let env ← ViveAudit.load modules
  let r ← ViveAudit.inspect env scope
  let info := [
    ("modules", toJson r.spec.modules),
    ("declarations", toJson r.spec.declarations),
    ("theorems", toJson r.spec.theorems),
    ("transitive_axioms", toJson r.axioms),
    ("kernel_declarations", toJson r.replayed)]
  if scope == .spec then return Json.mkObj info
  return Json.mkObj (("core",toJson r.core) :: info)

/-- Audit the umbrella module, optionally including every Core library module.
    The process loads the declarations as data, without project initializers. -/
def auditProject (coreDir : Option System.FilePath := none) : IO Json := do
  let modules ← match coreDir with
    | some dir => ViveAudit.coreModules dir
    | none => pure #[]
  replay (modules.push {module := `ViveProofs}) (if coreDir.isSome then .both else .spec)

private def auditModules (roots : List String) : IO Json := do
  let modules := roots.toArray.map fun n => {module := n.toName : Import}
  let mut core := false
  let mut spec := false
  for m in modules do
    if (`Vive).isPrefixOf m.module then core := true
    else if (`ViveProofs).isPrefixOf m.module then spec := true
    else throw <| IO.userError s!"expected a Vive or ViveProofs module, got {m.module}"
  replay modules (if core && spec then .both else if core then .core else .spec)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let report ← match args with
    | [] => auditProject
    | "--module" :: roots => auditModules roots
    | [dir] => auditProject (some (System.FilePath.mk dir))
    | _ => throw <| IO.userError "usage: proofAudit [core-directory | --module NAME...]"
  IO.println report.compress
