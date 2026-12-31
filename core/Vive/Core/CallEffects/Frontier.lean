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

private abbrev Assignment := String × TypeBindings.Env

/-- Both traversals enumerate precisely the concrete selections at one
    call. Repeated inputs can have few assignments even when there are
    many symbolic permutations. A projection of one position can have
    the opposite behavior. Stop as soon as either traversal finishes. -/
private structure Projection where
  request : Request
  forward : Std.HashMap String (List Assignment)
  patterns : List Request
  actuals : List Assignment
  seen : Std.HashSet Request := {}
  known : Std.HashSet Assignment := {}
  observe : List Ty → List Ty := id

private def Frontier.project (f : Frontier) (request : Request) : Projection := Id.run do
  let mut forward : Std.HashMap String (List Assignment) := {}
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
  return {request,forward,patterns := [request],actuals := [(f.root,f.inputs)]}

/-- Yield selections immediately: the first storage witness or denial
    can settle the query without exhausting even the smaller traversal. -/
private def Projection.next (p : Projection) (f : Frontier) : Option (Projection × List ProcInstance) := do
  let ⟨request,forward,(owner,site) :: patterns,input@(name,env) :: actuals,seen,known,observe⟩ := p | none
  -- Deduplicate by the observation, but select only full tuples from
  -- a real path. In particular, never synthesize an override key.
  let q := (owner,{site with types := observe site.types})
  let mut patterns := patterns
  let mut actuals := actuals
  let mut seen := seen
  let mut known := known
  let mut hits := []
  unless seen.contains q do
    seen := seen.insert q
    if site.types.all TypeGrowth.isGround then
      hits := [site]
    else
      if owner == f.root then hits := [site.subst f.inputs]
      for (caller,args) in f.callers[owner]?.getD [] do
        patterns := (caller,site.subst args) :: patterns
  unless known.contains input do
    known := known.insert input
    if name == request.1 then
      let call := request.2.subst env
      unless hits.contains call do hits := call :: hits
    for (child,params) in forward[name]?.getD [] do
      let args := params.map fun (n,t) => (n,t.subst env)
      actuals := (child,args) :: actuals
  return (⟨request,forward,patterns,actuals,seen,known,observe⟩,hits)

private def Frontier.covered (f : Frontier) (request : Request) (row : ProcedureBindings) : Bool := Id.run do
  if row.targets.isEmpty then return false
  let keys := Std.HashSet.ofList (row.targets.map Prod.fst)
  let mut projection := f.project request
  repeat
    let some (next,hits) := projection.next f | break
    unless hits.all (fun site => keys.contains site.types) do return false
    projection := next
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
  /-- Inputs observed by the default itself, in addition to its calls. -/
  bodyInputs : String → List Ty → List Ty := fun _ ts => ts
  requireBinding : Bool := false

/-- An ordinary helper can accept a wide tuple but inspect just one
    field. Trace parameter flow through the ordinary call graph, stopping
    at actual dispatch sites. Each such site must retain its whole key. -/
private def DispatchQuery.observed (query : DispatchQuery α) (methods : MethodLookup)
    (root : String) : Result (Std.HashSet (String × String)) := do
  let mut seeds := []
  let mut links := []
  let mut pending := [root]
  let mut seen : Std.HashSet String := {}
  repeat
    let name :: rest := pending | break
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let inputs := query.bodyInputs name ((query.params name).map Ty.var)
    for t in inputs do
      for (n,_) in TypeGrowth.variables t do seeds := (name,n) :: seeds
    for (child,types) in ← query.calls name do
      if (methods.lookup child).isSome then
        for t in types do
          for (n,_) in TypeGrowth.variables t do seeds := (name,n) :: seeds
      else
        pending := child :: pending
        for formal in query.params child, t in types do
          for (n,_) in TypeGrowth.variables t do
            links := ((name,n),(child,formal)) :: links
  return Dependents.members links seeds

/-- Keep the default's operands and enough other positions to distinguish
    all compatible exact keys. At most one key can then match a projection.
    Any tuple using the default either differs there already, or differs
    from that one key at some omitted position. Probe each such position
    separately. Exact implementations are checked by `canSelect` as usual. -/
private def Frontier.defaultViews (work : Frontier) (methods : MethodLookup) (query : DispatchQuery α)
    (owner : String) (site : ProcInstance) (row : ProcedureBindings) :
    Result (List (List Ty → List Ty) × List (List Ty)) := do
  let params := query.params site.name
  if params.length != site.types.length then return ([],[])
  let used ← query.observed methods site.name
  let (keep,rest) := params.zipIdx.partition fun (n,_) => used.contains (site.name,n)
  if rest.tail.isEmpty then return ([],[])
  -- A syntactically matching key can require two copies of an input
  -- that occurs just once. It neither excludes a default nor justifies
  -- keeping extra positions in the projection for this caller.
  let keys ← (row.targets.map Prod.fst).filterM (work.canSelect owner site.types)
  let mut groups := [keys.map List.toArray]
  let mut shared := []
  let mut probes := []
  for (n,i) in keep ++ rest do
    let mut split := []
    let mut separates := false
    for group in groups do
      if group.tail.isEmpty then continue
      let classes := Analysis.groupRows group fun key => (key[i]!,key)
      if classes.size > 1 then separates := true
      for (_,items) in classes do
        unless items.tail.isEmpty do split := items :: split
    groups := split
    if separates || used.contains (site.name,n) then shared := i :: shared
    else probes := i :: probes
  let view := fun (indices : List Nat) (types : List Ty) =>
    let args := types.toArray
    indices.map fun i => args[i]!
  if keys.isEmpty then return ([view shared],[])
  if probes.tail.isEmpty then return ([],[])
  return (probes.map fun i => view (i :: shared),keys)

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
  | project (work : Frontier) (projection : Projection)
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
    | .project work projection =>
      let some (next,hits) := projection.next work | return (rest,state)
      let resume := Task.project work next :: rest
      return (hits.foldr (fun i tasks => .select i :: tasks) resume,state)
    | .lift work =>
      let request@(owner,site) :: more := work.pending | return (rest,state)
      if work.seen.contains request then
        return (.lift {work with pending := more} :: rest,state)
      let resume := Task.lift {work with pending := more, seen := work.seen.insert request} :: rest
      if site.types.all TypeGrowth.isGround then return (.select site :: resume,state)
      let some row := methods.lookup site.name | return (.project work (work.project request) :: resume,state)
      let mut tasks := resume
      if row.hasDefault then
        unless query.safeDefault site.name do
          let projection := work.project request
          let (views,keys) ← work.defaultViews methods query owner site row
          if views.isEmpty then return (.project work projection :: resume,state)
          for observe in views do tasks := .project work {projection with observe} :: tasks
          for types in keys do
            let exact := {site with types}
            if query.needed exact then tasks := .select exact :: tasks
          return (tasks,state)
      else if !row.receivers.isEmpty || !row.families.isEmpty then
        return (.project work (work.project request) :: resume,state)
      else if query.requireBinding then tasks := .coverage work request row :: tasks
      for (ts,_) in row.targets do
        if query.needed {site with types := ts} then tasks := .override work owner site ts :: tasks
      if owner == work.root then
        let direct := site.subst work.inputs
        if query.needed direct then tasks := .select direct :: tasks
      return (tasks,state)
  result.2

end Vive.Core.CallPolicy
