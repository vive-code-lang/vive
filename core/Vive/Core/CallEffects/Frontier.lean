-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Tables
import Vive.Analysis.Worklist
import Vive.Core.Dependents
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

/-- Recover the equations imposed by a single exact override. Equivalent
    constraints have one key even when the call reorders its arguments. -/
private def equations? (types exact : List Ty) : Option TypeBindings.Env := do
  let bindings ← (TypeBindings.collectMany [] types exact).toOption
  guard (TypeBindings.substTuple types bindings == exact)
  return bindings.mergeSort fun x y => compare x.1 y.1 != .gt

/-- A recursive permutation preserves the multiset of its arguments.
    Conjugating a swap by a permutation gives another available swap
    (its inverse is a finite power). Swaps on a connected graph generate
    every ordering. Otherwise leave the precise path to the ordinary walk. -/
private def Frontier.permutation? (f : Frontier) (owner : String) (need : TypeBindings.Env) :
    Option Bool := do
  let names := need.map Prod.fst
  let values := need.map Prod.snd
  let mut possible := false
  let mut permutations := []
  let mut swaps := []
  let sources := f.callers[owner]?.getD []
  let sources := if owner == f.root then (owner,f.inputs) :: sources else sources
  for (caller,env) in sources do
    let args ← names.mapM fun n => env.lookup n
    if args.all TypeGrowth.isGround then
      if args == values then return true
      possible := possible || args.isPerm values
    else
      guard (caller == owner)
      let vars ← args.mapM fun t => match t with | .var n => some n | _ => none
      guard (vars.isPerm names)
      let perm := names.zip vars
      permutations := perm :: permutations
      if let [swap,_] := perm.filter (fun (a,b) => a != b) then swaps := swap :: swaps
  unless possible do return false
  let start :: _ := names | return true
  let edges ← (Analysis.Reachable.reachableFromRoots swaps fun (a,b) =>
    .ok (permutations.map fun p => ((p.lookup a).get!, (p.lookup b).get!))).toOption
  let linked := Dependents.members (edges ++ edges.map Prod.swap) [start]
  guard (names.all linked.contains)
  return true

/-- Follow the override's constraints, not every possible instantiation
    of the default. Pull a conjunction through one call at a time so two
    different paths cannot independently satisfy parts of the same key. -/
private def Frontier.canSelect (f : Frontier) (owner : String) (types exact : List Ty) : Bool := Id.run do
  let some requirements := equations? types exact | return false
  if let some possible := f.permutation? owner requirements then return possible
  let next : String × TypeBindings.Env → Result (List (String × TypeBindings.Env)) := fun (name,need) => do
    let values := need.map Prod.snd
    return (f.callers[name]?.getD []).filterMap fun (caller,env) => do
      let args ← need.mapM fun (n,_) => env.lookup n
      return (caller,← equations? args values)
  return !Analysis.Reachable.allFromRoots [(owner,requirements)] next fun (name,need) =>
    name != f.root || !need.all fun (n,t) => f.inputs.lookup n == some t

structure DispatchQuery (α : Type) where
  params : String → List String
  calls : String → Result (List (String × List Ty))
  needed : ProcInstance → Bool
  select : ProcInstance → Result (Option ProcInstance)
  witness : ProcInstance → Option α := fun _ => none
  issue : String → Option α := fun _ => none
  /-- All tuples using this ordinary default already satisfy the query. -/
  safeDefault : String → Bool := fun _ => false

/-- Substitute invariant inputs before deduplicating projections. Distinct
    parameter names can denote the same concrete argument in every call. -/
private def frontier (methods : MethodLookup) (root : ProcInstance)
    (query : DispatchQuery α) : Result (α ⊕ Frontier) := do
  let fixed ← invariantInputs [root] query.params fun name env => do
    return (← query.calls name).filterMap fun (n,ts) =>
      if (methods.lookup n).isSome then none else some (.ofCall n ts env)
  let mut callers : Std.HashMap String (List (String × TypeBindings.Env)) := {}
  let mut choices : List (String × ProcInstance) := []
  for (name,env) in fixed do
    if let some hit := query.issue name then return .inl hit
    for (n,ts) in ← query.calls name do
      let site := ProcInstance.ofCall n ts env
      if (methods.lookup n).isSome then
        if query.needed site then choices := (name,site) :: choices
      else
        callers := Analysis.prependRow callers (n,name,(query.params n).zip site.types)
  return .inr {root := root.name, inputs := (query.params root.name).zip root.types, callers, pending := choices}

private inductive Task where
  | body (target : ProcInstance)
  | lift (work : Frontier)

/-- Pull each request back through ordinary callers separately. Enter an
    actual selection as soon as it reaches the root, before expanding the
    remaining requests. One refusal or native storage witness suffices. -/
def firstDispatch? (methods : MethodLookup) (root : ProcInstance) (query : DispatchQuery α) :
    Result (Option α) := do
  let start : Std.HashSet ProcInstance × Option α := ({},none)
  let result ← Analysis.Worklist.run [Task.body root] start fun task rest (seen,_) => do
    match task with
    | .body target =>
      if seen.contains target then return (rest,(seen,none))
      if let some hit := query.witness target then return ([],(seen,some hit))
      match ← frontier methods target query with
      | .inl hit => return ([],(seen,some hit))
      | .inr work => return (.lift work :: rest,(seen.insert target,none))
    | .lift work =>
      let request@(owner,site) :: more := work.pending | return (rest,(seen,none))
      if work.seen.contains request then
        return (.lift {work with pending := more} :: rest,(seen,none))
      let overrides := (methods.lookup site.name).filter fun b =>
        b.hasDefault && !site.types.all TypeGrowth.isGround && query.safeDefault site.name
      if let some row := overrides then
        let mut tasks := Task.lift {work with pending := more, seen := work.seen.insert request} :: rest
        for (ts,_) in row.targets do
          let exact := {site with types := ts}
          if query.needed exact && work.canSelect owner site.types ts then
            if let some target ← query.select exact then tasks := .body target :: tasks
        return (tasks,(seen,none))
      let callers := work.callers[owner]?.getD []
      let pending := callers.foldl (fun xs (name,env) => (name,site.subst env) :: xs) more
      let resume := Task.lift {work with pending, seen := work.seen.insert request} :: rest
      if owner == work.root then
        if let some target ← query.select (site.subst work.inputs) then
          return (.body target :: resume,(seen,none))
      return (resume,(seen,none))
  return result.2

end Vive.Core.CallPolicy
