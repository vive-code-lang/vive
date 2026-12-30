-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Analysis.Reachable.Memo
import Vive.Core.Requirements.Predicate
import Vive.Core.Requirements.Uses
import Vive.Core.Check.BankEffects
import Vive.Core.CallEffects
import Vive.Core.CallEffects.Diagnostic
import Vive.Core.Effects.Policy
import Vive.Core.TypeGrowth

/-! Propagate each residual requirement to its callers under the call's type substitution.
    An explanation names the direct operation or forwarding call in that procedure. -/
namespace Vive.Core.Requirements

private abbrev Semantic := String × Predicate × List ProcInstance
private def Fact.semantic (f : Fact) : Semantic := (f.procedure,f.use.goal,f.use.selectedBodies)

structure Graph where
  roots : List Fact := []
  callers : Std.HashMap String (List Call) := {}

/-- A method obligation crossing a recursive edge can denote a whole
    orbit of type tuples. Identify the ordinary call groups lazily; a
    program without open method obligations needs no component index. -/
def recursiveEdges (workers : List α) (name : α → String) (children : α → List String) :
    String → String → Bool := Id.run do
  let rows := workers.toArray
  let ids := Std.HashMap.ofList ((workers.map name).zipIdx)
  let calls := rows.map fun q => (children q).filterMap fun child => ids[child]?
  let groups := TypeGrowth.labels rows.size (Vive.ControlFlow.components? calls).get!
  return fun caller callee =>
    match ids[caller]?,ids[callee]? with
    | some a, some b => groups[a]! == groups[b]!
    | _, _ => false

structure Context where
  program : Checked
  faults : CallRestrictions
  isolation : Thunk (Result CallRestrictions)
  workers : Option CallRestrictions
  procs : Std.HashMap String CheckedProc
  banks : Thunk BankEffects.Index
  objects? : Option (List Ty → Result (List Ty))
  disposal : TypeQuery (Ty.dropParams program.records)
  objectParams : TypeQuery (ObjectShape.parametersOf program.records)
  methods : Thunk (MethodIndex program.methods)
  recursive : Thunk (String → String → Bool)

def Context.ofProgram (p : Checked) (faults : CallRestrictions) (workers : Option CallRestrictions) : Context :=
  let procs := p.proceduresByName
  ⟨p, faults, Thunk.mk (fun _ => p.callRestrictions (faults.instances.map Prod.fst) .isolated),
    workers, procs, Thunk.mk (fun _ => BankEffects.index procs), ObjectShape.instances? p.records,
    TypeQuery.nominals p.records (Ty.dropParams p.records), ObjectShape.parameterQuery p.records,
    deferredIndex (fun _ => p.methods.index faults.instances.length),
    deferredIndex fun _ => recursiveEdges p.procs (·.decl.name) fun q =>
      (q.callSites.toOption.getD []).map Prod.fst⟩

abbrev Context.method? (ctx : Context) (name : String) := ctx.methods.get.read.lookup name

def Context.isConcrete (ctx : Context) (name : String) : Bool :=
  ctx.procs[name]?.any (·.decl.params.isEmpty)

private abbrev Context.parameters (c : Context) := Property.parameters c.program.records

private def Context.cachedParameters (c : Context) (kind : Property) (ty : Ty) :=
  match kind with
  | .dispose => c.disposal.val ty
  | .cObject => c.objectParams.val ty
  | _ => kind.parameters c.program.records ty

@[csimp] private theorem Context.parameters_eq : Context.parameters = Context.cachedParameters := by
  funext c kind t
  unfold cachedParameters
  split
  · exact (congrFun c.disposal.property t).symm
  · exact (congrFun c.objectParams.property t).symm
  · rfl

private def Context.sourceName (ctx : Context) (name : String) : String :=
  ctx.procs[name]?.elim name (·.decl.sourceName)

private def Context.describe (ctx : Context) : Origin → String
  | .call name => (Origin.call (ctx.sourceName name)).describe
  | op => op.describe

/-- An executable instance already has a checked callee closure. For a
    deferred recursive application outside it, resolve actual bindings
    before discharging the selected-call obligation. -/
private def Context.checkBindings (ctx : Context) (app : ProcInstance) : Result Unit := do
  let first ← ctx.program.selectMethod app
  if ctx.faults.selected.contains first then return
  let next := fun (i : ProcInstance) =>
    if ctx.faults.selected.contains i then .ok [] else ctx.program.indexedCallees ctx.procs i
  discard <| Analysis.Reachable.extendFromRoots [first] next {}

def reduce (ctx : Context) (procedure : String) (use : Use) : Result (List Fact) := do
  let program := ctx.program
  let fact := fun g => Fact.mk procedure { use with goal := g }
  let properties := fun (kind : Property) (ty : Ty) => do
    let some ps := ctx.parameters kind ty
      | throw s!"{use.location}: {ctx.describe use.origin}: {kind.refusal ty}"
    return ps.map fun n => fact (.property kind (.var n))
  match use.goal with
  | .property kind ty => properties kind ty
  | .integerLimit ty limit =>
    if ty matches .var _ then return [fact use.goal]
    (limit.check ty).mapError fun why => s!"{use.location}: {ctx.describe use.origin}: {why}"
    return []
  | .bytePlain ty =>
    unless TypeGrowth.isGround ty do return [fact use.goal]
    discard <| (ObjectShape.opening program.records (.view false ty) .bytes).mapError fun why =>
      s!"{use.location}: {ctx.describe use.origin}: '{ty.spelling}': {why}"
    return []
  | .sharedBank app i =>
    let pending := if ctx.isConcrete procedure then fun _ => false else BankEffects.conditional program.methods ctx.banks.get
    let reached ← (BankEffects.shared program.methods ctx.banks.get (app,i) pending).mapError
      fun why => s!"{use.location}: {ctx.describe use.origin} shares its auxiliary bank with {why}"
    return reached.filterMap fun key =>
      if pending key then some (fact (.sharedBank key.1 key.2)) else none
  | .restricted app policy =>
    if !ctx.isConcrete procedure && !app.types.isEmpty then return [fact use.goal]
    let some workers := ctx.workers | throw "missing worker effects"
    let name := if policy == .deadlockFree then "deadlock_free" else "restricted call"
    let explain := fun reason => s!"{use.location}: {name} '{ctx.sourceName app.name}': {reason}"
    unless workers.writtenEffect program ctx.procs .concurrent app == .safe && !workers.external app.name app.types do
      let detail ← if workers.external app.name app.types then pure " (storage with an implicit native provider)"
        else workers.explain program .concurrent app
      throw (explain ("requires a worker-safe target" ++ detail))
    let analysis : Effects.Context := ⟨program,ctx.procs,← ctx.isolation.get⟩
    (Effects.check analysis app policy).mapError explain
    return []
  | .isolated app | .workerSafe app =>
    let isolated := use.goal matches .isolated _
    let kind := if isolated then "isolated call" else "parallel worker"
    let effects ← if isolated then ctx.isolation.get else
      ctx.workers.elim (throw "missing worker effects") pure
    let policy := if isolated then CallPolicy.isolated else .concurrent
    let verdict := if ctx.isConcrete procedure then effects.writtenEffect program ctx.procs policy app
      else effects.callEffect app.name app.types
    match verdict with
    | .safe =>
      if effects.external app.name app.types then
        throw s!"{use.location}: {kind} '{ctx.sourceName app.name}' uses storage with an implicit native provider"
      -- Open type arguments can acquire an allocator or an opaque host
      -- representation even if the selected procedure never changes.
      if !ctx.isConcrete procedure && !app.types.isEmpty then return [fact use.goal]
      return []
    | .conditional =>
      if ctx.isConcrete procedure then throw s!"{use.location}: cannot establish {kind} safety for '{ctx.sourceName app.name}'"
      return [fact use.goal]
    | .excluded =>
      let reason := if isolated then "can fault, communicate or use a native provider"
        else "can fault or reach a foreign provider without the threadsafe contract"
      let detail ← effects.explain program policy app
      throw s!"{use.location}: {kind} '{ctx.sourceName app.name}' {reason}{detail}"
  | .disposeOnFault app ty =>
    match ctx.faults.callEffect app.name app.types with
    | .safe => return []
    | .excluded => properties .dispose ty
    | .conditional =>
      -- Closed callers must settle every live owner even if an imported
      -- summary cannot establish the concrete callee's effect.
      if ctx.isConcrete procedure then properties .dispose ty
      else return (guardedResidents program.records ty).map fun t => fact (.disposeOnFault app t)
  | .binding app =>
    if ctx.methods.get.read.target? app.name app.types |>.isSome then return []
    -- A generic library can be linked to a policy supplied by its concrete client.
    if ctx.isConcrete procedure then
      (ctx.checkBindings app).mapError fun e => s!"{use.location}: {e}"
      return []
    -- Retain the direct binding, but express a recursive substitution
    -- as a check on the enclosing application. Its body is mandatory;
    -- do not list every permutation as an independent method contract.
    if let .call via := use.origin then
      if !app.types.all TypeGrowth.isGround && ctx.recursive.get procedure via then
        let some q := ctx.procs[procedure]? | return [fact use.goal]
        let self := ProcInstance.mk procedure (q.decl.params.map Ty.var)
        return [⟨procedure,{use with goal := .binding self, selectedBodies := [self]}⟩]
    return [fact use.goal]

/-- Normalized direct uses and generic calls in one checked body. -/
structure Body where
  roots : List Fact
  calls : List (String × Call)

def indexCalls (edges : List (String × Call)) : Std.HashMap String (List Call) :=
  Analysis.groupRows edges id

def Graph.ofBodies (bodies : List Body) : Graph :=
  ⟨bodies.flatMap (·.roots), indexCalls (bodies.flatMap (·.calls))⟩

def Graph.seeded (bodies : List Body) (seeds : List Fact) : Graph :=
  let graph := Graph.ofBodies bodies
  {graph with roots := seeds ++ graph.roots}

def Call.actuals (c : Call) : Predicate → List Predicate
  | .property k (.var n) =>
    c.bindings.filterMap fun (param,t) => if param == n then some (.property k t) else none
  | g => [g.subst c.bindings]

private def selection (ctx : Context) (c : Call) (f : Fact) : List ProcInstance :=
  let guards := f.use.selectedBodies
  let inherited := if guards.isEmpty || c.bindings.all (fun (n,t) => t == .var n)
    then guards else guards.map (·.subst c.bindings)
  if (ctx.method? f.procedure).any (·.hasDefault) then
    let declared : Bool := match f.use.goal with
      | .property k (.var n) => (ctx.program.findProc? f.procedure).any (fun q => (bounds q.decl).contains (k,n))
      | _ => false
    if declared then [] else
      let head := ProcInstance.mk f.procedure (c.bindings.map Prod.snd)
      -- A recursive edge reuses its existing dispatch condition.
      head :: inherited.erase head
  else inherited

def Call.forward (c : Call) (p : Context) (fact : Fact) : Result (List Fact) :=
  let body := selection p c fact
  (c.actuals fact.use.goal).flatMapM fun goal =>
    reduce p c.caller ⟨goal, c.location, .call fact.procedure, body⟩

def Graph.consequences (g : Graph) (p : Context) (fact : Fact) : Result (List Fact) :=
  (g.callers[fact.procedure]?.getD []).flatMapM (·.forward p fact)

private theorem sameConsequences (g : Graph) (p : Context) {a b : Fact}
    (same : a.semantic = b.semantic) : g.consequences p a = g.consequences p b := by
  obtain ⟨name,⟨goal,loc,origin,selected⟩⟩ := a
  obtain ⟨name',⟨goal',loc',origin',selected'⟩⟩ := b
  simp only [Fact.semantic,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rfl

/-- Keep all source witnesses in discovery order while expanding their
    common obligations only once. -/
def Graph.facts (g : Graph) (p : Context) : Result (List Fact) :=
  Analysis.Reachable.memoFromRoots g.roots Fact.semantic (g.consequences p) (@sameConsequences g p)

def Table.ofFacts (facts : List Fact) : Table :=
  Id.run do
    let mut rows : Table := {}
    let mut seen : Std.HashSet Semantic := {}
    for f in facts do
      let key := f.semantic
      unless seen.contains key do
        seen := seen.insert key
        rows := Analysis.prependRow rows (f.procedure,f.use)
    return rows

def Graph.solve (g : Graph) (p : Context) : Result Table := do
  return Table.ofFacts (← g.facts p)

end Vive.Core.Requirements
