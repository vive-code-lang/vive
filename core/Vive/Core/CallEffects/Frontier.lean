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
  let ⟨request,forward,q@(owner,site) :: patterns,input@(name,env) :: actuals,seen,known⟩ := p | none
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
  return (⟨request,forward,patterns,actuals,seen,known⟩,hits)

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

private def support (types : List Ty) : List String := Id.run do
  let mut names : Std.HashSet String := {}
  for t in types do
    for (n,_) in TypeGrowth.variables t do names := names.insert n
  return names.toList.mergeSort

/-- Pull a nested default's exceptions back to concrete keys of the
    outer call. A partial key can exclude many completions. If any
    participating route leaves a variable open or a helper needs two
    different inverse substitutions, keep the child's entire demand. -/
private def exceptions? (root : ProcInstance) (entry : TypeBindings.Env)
    (links : Std.HashMap String (List Assignment)) (owner : String)
    (types : List Ty) (row : ProcedureBindings) : Option (List (List Ty)) := do
  let mut keys := []
  for (exact,_) in row.targets do
    let some need := equations? types exact | continue
    let mut pending := [(owner,need)]
    let mut seen : Std.HashMap String TypeBindings.Env := {}
    repeat
      let (name,fields) :: rest := pending | break
      pending := rest
      let sources := if name == root.name then [(root.name,entry)] else links.getD name []
      if name != root.name then
        if let some prior := seen[name]? then
          guard (prior == fields)
          continue
        seen := seen.insert name fields
      for (caller,env) in sources do
        let args ← fields.mapM fun (n,_) => env.lookup n
        let some lifted := equations? args (fields.map Prod.snd) | continue
        if name == root.name then
          let key := TypeBindings.substTuple root.types lifted
          guard (key.all TypeGrowth.isGround)
          keys := key :: keys
        else pending := (caller,lifted) :: pending
  return keys

/-- Each storage observation or selected call can independently settle
    the query. Keep all parameters of one key together, but never take
    the product of otherwise independent keys. Pull each demand through
    ordinary calls, including cycles that permute its arguments. -/
private def DispatchQuery.observed (query : DispatchQuery α) (methods : MethodLookup)
    (site : ProcInstance) : Result (List (List String) × List (List Ty)) := do
  let root := site.name
  let mut seeds : List (String × List String) := []
  let mut links : Std.HashMap String (List Assignment) := {}
  let mut nested : List (String × List Ty × ProcedureBindings) := []
  -- A receiver fixed at entry can pass through several helpers.
  -- Classify its selection only after every incoming edge agrees.
  -- Retain the original expressions for lifting exact keys below.
  let fixed ← invariantInputs [site] query.params fun name env => do
    return (← query.calls name).filterMap fun (child,ts) =>
      if child == root || (methods.lookup child).any (!·.hasDefault) then none
      else some (.ofCall child ts env)
  for (name,env) in fixed do
    let inputs := query.bodyInputs name ((query.params name).map Ty.var)
    for t in inputs do seeds := (name,support [t]) :: seeds
    for (child,types) in ← query.calls name do
      if let some row := methods.lookup child then
        -- Apply the same open-site test as the frontier. A selected
        -- receiver or specialized helper can ignore its entire key.
        if !query.needed (.ofCall child types env) then continue
        if !row.hasDefault || child == root || (query.params child).length != types.length then
          seeds := (name,support types) :: seeds
          continue
        nested := (name,types,row) :: nested
      links := Analysis.prependRow links (child,name,(query.params child).zip types)
  let entry := (query.params root).zip site.types
  let mut exceptions := []
  for (owner,types,row) in nested do
    match exceptions? site entry links owner types row with
    | some keys => exceptions := keys ++ exceptions
    | none => seeds := (owner,support types) :: seeds
  let mut visited : Std.HashSet (String × List String) := {}
  let mut demands := []
  repeat
    let key@(name,fields) :: rest := seeds | break
    seeds := rest
    if fields.isEmpty || visited.contains key then continue
    visited := visited.insert key
    if name == root then demands := fields :: demands
    for (caller,env) in links.getD name [] do
      let args := fields.map fun n => (Ty.var n).subst env
      seeds := (caller,support args) :: seeds
  -- Even a call-free default can have a declaration issue.
  return (if demands.isEmpty then [[]] else demands,exceptions)

/-- Pull the default's observable arguments back through each call.
    Keep just the *set* of variables needed to reconstruct the full
    tuple. Reordering unobserved fields does not create another node. -/
private structure View where
  owner : String
  observed : List Ty
  support : List String
  deriving BEq, Hashable

private def View.restrict (node : View) (env : TypeBindings.Env) :=
  node.support.map fun n => (n,(Ty.var n).subst env)

/-- For an observation with k reachable overrides, k+1 different
    completions guarantee a default. Replay actual assignments, never
    a Cartesian product of independently reachable argument values. -/
private structure Replay where
  target : View
  counts : Std.HashMap (List Ty) Nat
  pending : List View
  seen : Std.HashSet View := {}
  edges : Std.HashMap View (List (View × TypeBindings.Env)) := {}
  inputs : List (View × TypeBindings.Env) := []
  samples : Std.HashMap (View × List Ty) (Std.HashSet TypeBindings.Env) := {}

private def Frontier.replay? (work : Frontier) (methods : MethodLookup) (query : DispatchQuery α)
    (owner : String) (site : ProcInstance) (row : ProcedureBindings) :
    Result (Option (List Replay × List (List Ty))) := do
  let params := query.params site.name
  if params.length != site.types.length then return none
  let vars := support site.types
  let (demands,exceptions) ← query.observed methods site
  let mut views := []
  for fields in demands do
    let observe := fun (types : List Ty) =>
      (params.zip types).filterMap fun (n,t) => if fields.contains n then some t else none
    let target : View := ⟨owner,observe site.types,vars⟩
    if (support target.observed).length == vars.length then return none
    views := (target,observe) :: views
  -- Each exception is checked via the outer call. A displaced inner
  -- override is never entered directly. Count those same keys when
  -- looking for a tuple on which all required defaults can run.
  let candidates := (row.targets.map Prod.fst ++ exceptions).eraseDups
  let keys ← candidates.filterM (work.canSelect owner site.types)
  let replays := views.map fun (target,observe) =>
    let counts := keys.foldl (init := ({} : Std.HashMap (List Ty) Nat)) fun m key =>
      let args := observe key
      m.insert args (m.getD args 0 + 1)
    {target,counts,pending := [target] : Replay}
  return some (replays,keys)

/-- Every retained variable at the source of an edge occurs in at
    least one expression at its destination. Distinct assignments stay
    distinct along that edge, even with repeated or dropped arguments.
    Thus the same k+1 limit is valid at intermediate nodes. -/
private def Replay.expand (r : Replay) (work : Frontier) (node : View) (rest : List View) :
    Replay := Id.run do
  if r.seen.contains node then return {r with pending := rest}
  let mut inputs := r.inputs
  if node.owner == work.root || node.support.isEmpty then
    inputs := (node,node.restrict work.inputs) :: inputs
  let mut pending := rest
  let mut edges := r.edges
  unless node.support.isEmpty do
    for (caller,env) in work.callers.getD node.owner [] do
      let fields := node.restrict env
      let source : View := ⟨caller,TypeBindings.substTuple node.observed env,support (fields.map Prod.snd)⟩
      edges := Analysis.prependRow edges (source,node,fields)
      pending := source :: pending
  return {r with inputs,pending,edges,seen := r.seen.insert node}

private def Replay.next (r : Replay) (site : ProcInstance) :
    Option (Replay × List ProcInstance) := do
  let (node,env) :: rest := r.inputs | none
  let args := TypeBindings.substTuple node.observed env
  let key := (node,args)
  let known := r.samples.getD key {}
  if known.size > r.counts.getD args 0 || known.contains env then
    return ({r with inputs := rest},[])
  let mut inputs := rest
  for (child,fields) in r.edges.getD node [] do
    let entry := fields.map fun (n,t) => (n,t.subst env)
    inputs := (child,entry) :: inputs
  let hits := if node == r.target then [site.subst env] else []
  return ({r with inputs,samples := r.samples.insert key (known.insert env)},hits)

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
  | sample (work : Frontier) (projection : Projection) (replay : Replay)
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
    | .sample work projection replay =>
      -- Repeated inputs can exhaust the concrete walk before the
      -- symbolic graph is built. Stop when either proof is complete.
      if let node :: more := replay.pending then
        let some (p,hits) := projection.next work | return (rest,state)
        let resume := Task.sample work p (replay.expand work node more) :: rest
        return (hits.foldr (fun i tasks => .select i :: tasks) resume,state)
      let some (next,hits) := replay.next projection.request.2 | return (rest,state)
      let resume := Task.sample work projection next :: rest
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
          let some (replays,keys) ← work.replay? methods query owner site row
            | return (.project work projection :: resume,state)
          for replay in replays do tasks := .sample work projection replay :: tasks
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
