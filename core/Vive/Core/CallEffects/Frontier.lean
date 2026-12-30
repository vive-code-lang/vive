-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Tables
import Vive.Analysis.Worklist
import Vive.Core.Instantiation.Selection
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth.Variables

namespace Vive.Core.CallPolicy

/-- Retain only arguments that agree along every incoming path. Each
    revisit removes at least one assignment; no tuple product is needed. -/
def invariantInputs (roots : List ProcInstance) (params : String → List String)
    (next : String → TypeBindings.Env → Result (List ProcInstance)) :
    Result (Std.HashMap String TypeBindings.Env) :=
  Analysis.Worklist.run roots {} fun i rest known => do
    let inputs := (params i.name).zip i.types
    let common ← match known[i.name]? with
      | none => pure (inputs.filter fun (_,t) => TypeGrowth.isGround t)
      | some prior => pure (prior.filter fun (k,t) => inputs.lookup k == some t)
    if known[i.name]? == some common then return (rest,known)
    return ((← next i.name common) ++ rest,known.insert i.name common)

private abbrev Request := String × ProcInstance

private structure Frontier where
  root : String
  inputs : TypeBindings.Env
  callers : Std.HashMap String (List (String × TypeBindings.Env))
  pending : List Request
  seen : Std.HashSet Request := {}

/-- Substitute invariant inputs before deduplicating projections. Distinct
    parameter names can denote the same concrete argument in every call. -/
private def frontier (methods : MethodLookup) (root : ProcInstance)
    (params : String → List String) (calls : String → Result (List (String × List Ty)))
    (needed : ProcInstance → Bool) (issue : String → Option α) : Result (α ⊕ Frontier) := do
  let fixed ← invariantInputs [root] params fun name env => do
    return (← calls name).filterMap fun (n,ts) =>
      if (methods.lookup n).isSome then none else some (.ofCall n ts env)
  let mut callers : Std.HashMap String (List (String × TypeBindings.Env)) := {}
  let mut choices : List (String × ProcInstance) := []
  for (name,env) in fixed do
    if let some hit := issue name then return .inl hit
    for (n,ts) in ← calls name do
      let site := ProcInstance.ofCall n ts env
      if (methods.lookup n).isSome then
        if needed site then choices := (name,site) :: choices
      else
        callers := Analysis.prependRow callers (n,name,(params n).zip site.types)
  return .inr {root := root.name, inputs := (params root.name).zip root.types, callers, pending := choices}

private inductive Task where
  | body (target : ProcInstance)
  | lift (work : Frontier)

/-- Pull each request back through ordinary callers separately. Enter an
    actual selection as soon as it reaches the root, before expanding the
    remaining requests. One refusal or native storage witness suffices. -/
def firstDispatch? (methods : MethodLookup) (root : ProcInstance)
    (params : String → List String) (calls : String → Result (List (String × List Ty)))
    (needed : ProcInstance → Bool) (select : ProcInstance → Result (Option ProcInstance))
    (witness : ProcInstance → Option α) (issue : String → Option α := fun _ => none) :
    Result (Option α) := do
  let start : Std.HashSet ProcInstance × Option α := ({},none)
  let result ← Analysis.Worklist.run [Task.body root] start fun task rest (seen,_) => do
    match task with
    | .body target =>
      if seen.contains target then return (rest,(seen,none))
      if let some hit := witness target then return ([],(seen,some hit))
      match ← frontier methods target params calls needed issue with
      | .inl hit => return ([],(seen,some hit))
      | .inr work => return (.lift work :: rest,(seen.insert target,none))
    | .lift work =>
      let request@(owner,site) :: more := work.pending | return (rest,(seen,none))
      if work.seen.contains request then
        return (.lift {work with pending := more} :: rest,(seen,none))
      let callers := work.callers[owner]?.getD []
      let pending := callers.foldl (fun xs (name,env) => (name,site.subst env) :: xs) more
      let resume := Task.lift {work with pending, seen := work.seen.insert request} :: rest
      if owner == work.root then
        if let some target ← select (site.subst work.inputs) then
          return (.body target :: resume,(seen,none))
      return (resume,(seen,none))
  return result.2

end Vive.Core.CallPolicy
