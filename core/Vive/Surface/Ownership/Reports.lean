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

/- Estimate the equivalent ordinary match and cleanup syntax for inspection.
   Count an authored fallback once, even when many alternatives use it. -/
private def cleanupCost (exit : FailureExit) : Nat :=
  exit.cleanup.foldl (fun n d => n + if d.policy == some .replace then 7 else 5) 3

private structure Cost where
  checked : CheckedFunction
  types : TypeEnv
  plan : FunctionPlan

mutual
  private partial def exprCost (c : Cost) (e : Expr) : Nat :=
    let child := exprCost c
    1 + match e with
      | .unary _ x | .field x _ | .awaitTask _ x | .propagate _ x => child x
      | .binary _ x y | .index x _ y => child x + child y
      | .window a _ b z => child a + child b + child z
      | .call _ xs => xs.foldl (fun n x => n + child x) 0
      | .matchValue _ value arms => arms.foldl (fun n (_,names,_,arm) =>
          n + 1 + names.size + child arm) (child value)
      | .spawn _ body => blockCost c body
      | _ => 0

  private partial def stmtCost (c : Cost) (s : Stmt) : Nat := Id.run do
    let expr := exprCost c
    let block := blockCost c
    match s with
    | .usingOwner _ _ e =>
      let refusal := (c.plan.failures[s.site.key]?.map (fun f => 2 + cleanupCost f)).getD 3
      return expr e + refusal + 3
    | .patternBind _ _ e failed =>
      let n := (c.types.alternatives (c.checked.info e).type).size
      return expr e + n + (n-1) * block failed + 1
    | .ret _ (some e) =>
      if let some failure := c.plan.failures[s.site.key]? then
        return expr e + cleanupCost failure
      return 1 + expr e
    | .bind _ _ e | .assign _ e | .assignField _ _ e =>
      if let .propagate question value := e then
        if let some failure := c.plan.failures[question.toSite.key]? then
          return expr value + cleanupCost failure + (if s matches .bind .. then 3 else 5)
      return 1 + expr e
    | .capture _ e | .unpack _ _ e => return 1 + expr e
    | .store _ a b => return 1 + expr a + expr b
    | .branch e a b => return 1 + expr e + block a + block b
    | .loop e b | .count _ e b => return 1 + expr e + block b
    | .matchValue _ e arms => return arms.foldl (fun n (_,_,b) => n + block b + 1) (1 + expr e)
    | .taskScope _ b => return 1 + block b
    | .ret _ none | .transfer _ => return 1

  private partial def blockCost (c : Cost) (body : Array Stmt) : Nat :=
    body.foldl (fun n s => n + stmtCost c s) 0
end

private def scopeCost (p : Program) : Nat := Id.run do
  let plans := Std.HashMap.ofList <| (p.units.zip p.ownership).toList.map (fun ((name,_),plan) => (name,plan))
  let mut cost := 0
  for f in p.checked.functions do
    let .function {body := .statements stmts,..} := f.decl.value | continue
    let plan := (plans[f.path]?.bind fun group => group.functions[f.decl.name.text]?).getD {}
    cost := cost + blockCost ⟨f,p.checked.types,plan⟩ stmts
  return cost

/-- The ordered exit plans come from the same ownership check that admitted the program. -/
def scopeInspection (p : Program) : Json := Id.run do
  let some authority := scopeAuthority p | return Json.mkObj []
  let s := p.failureScopes
  let exits := failures p
  let mut report := authority.mergeObj <| Json.mkObj [
    ("marked_owners",toJson s.markedOwners),("failure_sites",toJson exits.size),("failures",.arr exits),
    ("scope_cost",toJson (scopeCost p)),("ownership_checked",toJson (!p.ownership.isEmpty)),("loop_scope",toJson s.loopScope),
    ("module_scope",toJson s.moduleScope)]
  if s.loopScope && s.publicAdmission && !s.usesCount then
    report := report.setObjVal! "loop_profile" (toJson "standalone-private-one-marked-owner-v1")
  if let some tails := p.terminalTails then
    report := report.setObjVal! "terminal_sharing" (tails.report s.experimental)
  return Json.mkObj [("failure_scope_report",report)]

end Vive.Surface.Ownership
