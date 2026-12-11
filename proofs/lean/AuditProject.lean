-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveAudit

open Lean

/-- Audit the umbrella module, optionally including every Core library module.
    The process loads the declarations as data, without project initializers. -/
def auditProject (coreDir : Option System.FilePath := none) : IO Json := do
  let modules ← match coreDir with
    | some dir => ViveAudit.coreModules dir
    | none => pure #[]
  let env ← ViveAudit.load (modules.push {module := `ViveProofs})
  let r ← ViveAudit.inspect env (if coreDir.isSome then .both else .spec)
  let info := [
    ("modules", toJson r.spec.modules),
    ("declarations", toJson r.spec.declarations),
    ("theorems", toJson r.spec.theorems),
    ("transitive_axioms", toJson r.axioms),
    ("kernel_declarations", toJson r.replayed)]
  if coreDir.isNone then return Json.mkObj info
  return Json.mkObj (("core",toJson r.core) :: info)

def main (args : List String) : IO Unit := do
  let root ← match args with
    | [] => pure none
    | [dir] => pure (some (System.FilePath.mk dir))
    | _ => throw <| IO.userError "usage: proofAudit [core-directory]"
  initSearchPath (← findSysroot)
  IO.println (← auditProject root).compress
