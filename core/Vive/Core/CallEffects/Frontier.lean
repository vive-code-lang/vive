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
  -- A method may omit a position or repeat another one. Include the
  -- positions that can rotate into the key, but constrain only the key.
  let mut deps := []
  for (callee,sources) in f.callers do
    for (caller,env) in sources do
      for (n,t) in env do
        if let .var v := t then deps := ((caller,v),(callee,n)) :: deps
  let needed := Dependents.members deps (need.map fun (n,_) => (owner,n))
  let names := needed.toList.filterMap fun (n,v) => if n == owner then some v else none
  let values := need.map Prod.snd
  let mut possible := false
  let mut permutations := []
  let mut swaps := []
  let mut links := []
  let mut generators := []
  let mut pending := [owner]
  let mut positions : Std.HashMap String (List String) := .ofList [(owner,names)]
  repeat
    let name :: rest := pending | break
    pending := rest
    let slots := positions[name]!
    let sources := f.callers[name]?.getD []
    let sources := if name == f.root then (name,f.inputs) :: sources else sources
    for (caller,env) in sources do
      let args ← slots.mapM fun n => env.lookup n
      if args.all TypeGrowth.isGround then
        let assignment := names.zip args
        if need.all (fun (n,t) => assignment.lookup n == some t) then return true
        let unused := values.foldl (fun xs t => xs.erase t) args
        possible := possible || unused.length + values.length == args.length
        continue
      let vars ← args.mapM fun t => match t with | .var n => some n | _ => none
      links := (name,caller) :: links
      -- Fix a coordinate system for each forwarding helper. A second
      -- route through that helper induces a permutation of the first.
      let some before := positions[caller]? | do
        guard (allDistinct vars)
        positions := positions.insert caller vars
        pending := caller :: pending
        continue
      if vars == before then continue
      guard (vars.isPerm before)
      let rename := before.zip names
      let perm := names.zip (vars.map fun v => (rename.lookup v).get!)
      permutations := perm :: permutations
      generators := caller :: generators
      if let [swap,_] := perm.filter (fun (a,b) => a != b) then swaps := swap :: swaps
  unless possible do return false
  let start :: _ := names | return true
  -- Two acyclic entries are alternatives, not repeatable operations.
  let cyclic := Dependents.members links [owner]
  guard (generators.all cyclic.contains)
  let edges ← (Analysis.Reachable.reachableFromRoots swaps fun (a,b) =>
    .ok (permutations.map fun p => ((p.lookup a).get!, (p.lookup b).get!))).toOption
  let linked := Dependents.members (edges ++ edges.map Prod.swap) [start]
  guard (names.all linked.contains)
  return true

/-- Follow the override's constraints, not every possible instantiation
    of the default. Pull a conjunction through one call at a time so two
    different paths cannot independently satisfy parts of the same key. -/
private def Frontier.canSelect (f : Frontier) (owner : String) (types exact : List Ty) : Result Bool := do
  let some requirements := equations? types exact | return false
  let start : Std.HashSet (String × TypeBindings.Env) × Bool := ({},false)
  let result ← Analysis.Worklist.run [(owner,requirements)] start fun key rest (seen,_) => do
    if seen.contains key then return (rest,(seen,false))
    let (name,need) := key
    if name == f.root && need.all (fun (n,t) => f.inputs.lookup n == some t) then
      return ([],(seen,true))
    -- The recursive worker may sit behind several ordinary helpers.
    let seen := seen.insert key
    if let some possible := f.permutation? name need then
      return (if possible then [] else rest,(seen,possible))
    let values := need.map Prod.snd
    let mut pending := rest
    for (caller,env) in f.callers[name]?.getD [] do
      let some args := need.mapM (fun (n,_) => env.lookup n) | continue
      if let some lifted := equations? args values then pending := (caller,lifted) :: pending
    return (pending,(seen,false))
  return result.2

/-- Two exact traversals decide the same coverage question. A projection
    of one position has few symbolic forms even on distinct inputs; with
    repeated inputs there may instead be very few concrete assignments.
    Advance them together and stop when either finishes or finds a hole. -/
private def Frontier.covered (f : Frontier) (request : Request) (row : ProcedureBindings) : Bool := Id.run do
  if row.targets.isEmpty then return false
  let keys := Std.HashSet.ofList (row.targets.map Prod.fst)
  let mut forward : Std.HashMap String (List (String × TypeBindings.Env)) := {}
  let mut names := [request.1]
  let mut relevant : Std.HashSet String := {}
  repeat
    let name :: rest := names | break
    names := rest
    if relevant.contains name then continue
    relevant := relevant.insert name
    for (caller,env) in f.callers[name]?.getD [] do
      forward := Analysis.prependRow forward (caller,name,env)
      names := caller :: names
  let mut patterns := [request]
  let mut seen : Std.HashSet Request := {}
  let mut actuals := [(f.root,f.inputs)]
  let mut known : Std.HashSet (String × TypeBindings.Env) := {}
  repeat
    let q@(owner,site) :: earlier := patterns | break
    patterns := earlier
    unless seen.contains q do
      seen := seen.insert q
      if site.types.all TypeGrowth.isGround then
        unless keys.contains site.types do return false
      else
        if owner == f.root && !keys.contains (site.subst f.inputs).types then return false
        for (caller,env) in f.callers[owner]?.getD [] do
          patterns := (caller,site.subst env) :: patterns
    let input@(name,env) :: later := actuals | break
    actuals := later
    unless known.contains input do
      known := known.insert input
      if name == request.1 && !keys.contains (request.2.subst env).types then return false
      for (child,params) in forward[name]?.getD [] do
        let args := params.map fun (n,t) => (n,t.subst env)
        actuals := (child,args) :: actuals
  return true

structure DispatchQuery (α : Type) where
  params : String → List String
  calls : String → Result (List (String × List Ty))
  needed : ProcInstance → Bool
  select : ProcInstance → Result (Option ProcInstance)
  witness : ProcInstance → Option α := fun _ => none
  issue : String → Option α := fun _ => none
  /-- All tuples using this ordinary default already satisfy the query. -/
  safeDefault : String → Bool := fun _ => false
  requireBinding : Bool := false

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
  | select (site : ProcInstance)
  | lift (work : Frontier)
  | override (work : Frontier) (owner : String) (site : ProcInstance) (types : List Ty)
  | coverage (work : Frontier) (request : Request) (row : ProcedureBindings)

/-- Pull each request back through ordinary callers separately. Enter an
    actual selection as soon as it reaches the root, before expanding the
    remaining requests. One refusal or native storage witness suffices. -/
def firstDispatch? (methods : MethodLookup) (root : ProcInstance) (query : DispatchQuery α) :
    Result (Option α) := do
  let start : Std.HashSet ProcInstance × Result (Option α) := ({},.ok none)
  let result ← Analysis.Worklist.run [Task.body root] start fun task rest state => do
    let (seen,pendingResult) := state
    match task with
    | .select site =>
      -- An unavailable binding leaves this path open. A known refusal
      -- on another path is decisive regardless of visitation order.
      match query.select site with
      | .error e => return (rest,(seen,.error e))
      | .ok none => return (rest,state)
      | .ok (some target) => return (.body target :: rest,state)
    | .body target =>
      if seen.contains target then return (rest,state)
      if let some hit := query.witness target then return ([],(seen,.ok (some hit)))
      match ← frontier methods target query with
      | .inl hit => return ([],(seen,.ok (some hit)))
      | .inr work => return (.lift work :: rest,(seen.insert target,pendingResult))
    | .coverage work request row =>
      if !pendingResult.isOk || work.covered request row then return (rest,state)
      return (rest,(seen,.error request.2.unbound))
    | .override work owner site types =>
      if ← work.canSelect owner site.types types then
        return (.select {site with types} :: rest,state)
      return (rest,state)
    | .lift work =>
      let request@(owner,site) :: more := work.pending | return (rest,state)
      if work.seen.contains request then
        return (.lift {work with pending := more} :: rest,state)
      let overrides := (methods.lookup site.name).filter fun b =>
        !site.types.all TypeGrowth.isGround &&
          (if b.hasDefault then query.safeDefault site.name else b.receivers.isEmpty && b.families.isEmpty)
      if let some row := overrides then
        let mut tasks := Task.lift {work with pending := more, seen := work.seen.insert request} :: rest
        if !row.hasDefault && query.requireBinding then tasks := .coverage work request row :: tasks
        for (ts,_) in row.targets do
          if query.needed {site with types := ts} then tasks := .override work owner site ts :: tasks
        if owner == work.root then
          let direct := site.subst work.inputs
          if query.needed direct then tasks := .select direct :: tasks
        return (tasks,state)
      let callers := work.callers[owner]?.getD []
      let pending := callers.foldl (fun xs (name,env) => (name,site.subst env) :: xs) more
      let resume := Task.lift {work with pending, seen := work.seen.insert request} :: rest
      if owner == work.root then return (.select (site.subst work.inputs) :: resume,state)
      return (resume,state)
  result.2

end Vive.Core.CallPolicy
