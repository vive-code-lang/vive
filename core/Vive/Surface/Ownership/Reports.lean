-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import Lean.Data.Json

namespace Vive.Surface.Ownership
open Lean

def scopeAuthority (p : Program) : Option Json := do
  let s := p.failureScopes
  guard s.marked
  return Json.mkObj [("experimental",toJson s.experimental),("public_admission",toJson s.publicAdmission)]

def checkedSourceProfile (p : Program) (requested : String) : String :=
  if p.failureScopes.marked && !p.failureScopes.usesCount then "control" else requested

private def dutyJson (d : Duty) : Json :=
  let policy := d.policy.map fun k => match k with | .keep => "keep" | .replace => "replace"
  Json.mkObj [("name",toJson d.source.text),("type",toJson d.ty.spelling),("line",toJson d.source.line),
    ("column",toJson d.source.column),("policy",toJson policy)]

/-- Use declaration and source order, independently of the hash tables used during analysis. -/
private def failures (p : Program) : Array Json := Id.run do
  let mut rows := #[]
  for (path,m) in p.units, plan in p.ownership do
    for d in m.declarations do
      let name := d.name.text
      let some f := plan.functions[name]? | continue
      let ordered := f.failures.toList.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
      for ((line,column),exit) in ordered do
        rows := rows.push <| Json.mkObj [("source",toJson path),("function",toJson name),
          ("line",toJson line),("column",toJson column),("cleanup",.arr (exit.cleanup.map dutyJson))]
  return rows

/-- The ordered exit plans come from the same ownership check that admitted the program. -/
def scopeInspection (p : Program) : Json := Id.run do
  let some authority := scopeAuthority p | return Json.mkObj []
  let s := p.failureScopes
  let exits := failures p
  let mut report := authority.mergeObj <| Json.mkObj [
    ("marked_owners",toJson s.markedOwners),("failure_sites",toJson exits.size),("failures",.arr exits),
    ("scope_cost",toJson p.scopeCost),("ownership_checked",toJson (!p.ownership.isEmpty)),("loop_scope",toJson s.loopScope),
    ("module_scope",toJson s.moduleScope)]
  if s.loopScope && s.publicAdmission && !s.usesCount then
    report := report.setObjVal! "loop_profile" (toJson "standalone-private-one-marked-owner-v1")
  if let some tails := p.terminalTails then
    report := report.setObjVal! "terminal_sharing" (tails.report s.experimental)
  return Json.mkObj [("failure_scope_report",report)]

end Vive.Surface.Ownership
