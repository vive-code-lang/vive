-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Requirements.Predicate
import Vive.Core.Check.BankEffects
import Vive.Core.Effects.Policy

/-! Propagate each residual requirement to its callers under the call's type substitution.
    An explanation names the direct operation or forwarding call in that procedure. -/
namespace Vive.Core.Requirements

inductive Origin where
  | direct (operation : String)
  | call (procedure : String)
  deriving DecidableEq, Inhabited, Repr

def Origin.describe : Origin → String
  | .direct op => op
  | .call name => s!"call '{name}'"

structure Use where
  goal : Predicate
  location : String
  origin : Origin
  selectedBody : Option Application := none
  deriving DecidableEq, Inhabited, Repr

def Use.reported (u : Use) : Sum Predicate Application :=
  u.selectedBody.elim (.inl u.goal) .inr

def Use.insertReported (row : List Use) (u : Use) : List Use :=
  if row.any (·.reported == u.reported) then row else u :: row

def Use.rename (u : Use) (name : String → String) : Use := {u with
  goal := match u.goal with
    | .binding n ts => .binding (name n) ts
    | .isolated a => .isolated {a with name := name a.name}
    | .restricted a policy => .restricted {a with name := name a.name} policy
    | .sharedBank a i => .sharedBank {a with name := name a.name} i
    | .workerSafe a => .workerSafe {a with name := name a.name}
    | .disposeOnFault a t => .disposeOnFault {a with name := name a.name} t
    | other => other
  origin := match u.origin with | .call n => .call (name n) | other => other
  selectedBody := u.selectedBody.map fun app => {app with name := name app.name}}

structure Call where
  caller : String
  location : String
  bindings : List (String × Ty)

structure Fact where
  procedure : String
  use : Use
  deriving DecidableEq, Inhabited

private abbrev Semantic := String × Predicate × Option Application
private def Fact.semantic (f : Fact) : Semantic := (f.procedure,f.use.goal,f.use.selectedBody)

instance : Hashable Fact := ⟨fun f => hash (f.procedure,f.use.goal,f.use.selectedBody,f.use.location)⟩

abbrev Table := Std.HashMap String (List Use)

structure Graph where
  roots : List Fact := []
  callers : Std.HashMap String (List Call) := {}

structure Context where
  program : Checked
  faults : CallRestrictions
  isolation : Thunk (Result CallRestrictions)
  workers : Option CallRestrictions
  procs : Std.HashMap String CheckedProc
  banks : Thunk BankEffects.Index
  objects? : Option (List Ty → Result (List Ty))

def Context.ofProgram (p : Checked) (faults : CallRestrictions) (workers : Option CallRestrictions) : Context :=
  let procs := p.proceduresByName
  ⟨p, faults, Thunk.mk (fun _ => p.callRestrictions (faults.instances.map Prod.fst) .isolated),
    workers, procs, Thunk.mk (fun _ => BankEffects.index procs), ObjectShape.instances? p.records⟩

def Context.isConcrete (ctx : Context) (name : String) : Bool :=
  ctx.procs[name]?.any (·.decl.params.isEmpty)

def reduce (ctx : Context) (procedure : String) (use : Use) : Result (List Fact) := do
  let program := ctx.program
  let fact := fun g => Fact.mk procedure { use with goal := g }
  let properties := fun (kind : Property) (ty : Ty) => do
    let some ps := kind.parameters program.records ty
      | throw s!"{use.location}: {use.origin.describe}: {kind.refusal ty}"
    return ps.map fun n => fact (.property kind (.var n))
  match use.goal with
  | .property kind ty => properties kind ty
  | .sharedBank app i =>
    let pending := if ctx.isConcrete procedure then fun _ => false else BankEffects.conditional program.methods
    let reached ← (BankEffects.shared program.methods ctx.banks.get (⟨app.name,app.types⟩,i) pending).mapError
      fun why => s!"{use.location}: {use.origin.describe} shares its auxiliary bank with {why}"
    return reached.filterMap fun key =>
      if pending key then some (fact (.sharedBank ⟨key.1.name,key.1.types⟩ key.2)) else none
  | .restricted app policy =>
    if !ctx.isConcrete procedure && !app.types.isEmpty then return [fact use.goal]
    let some workers := ctx.workers | throw "missing worker effects"
    let name := if policy == .deadlockFree then "deadlock_free" else "restricted call"
    let explain := fun reason => s!"{use.location}: {name} '{app.name}': {reason}"
    unless workers.callEffect app.name app.types == .safe && !workers.external app.types do
      let detail ← workers.explain program .concurrent ⟨app.name,app.types⟩
      throw (explain ("requires a worker-safe target" ++ detail))
    let analysis : Effects.Context := ⟨program,ctx.procs,← ctx.isolation.get⟩
    (Effects.check analysis ⟨app.name,app.types⟩ policy).mapError explain
    return []
  | .isolated app | .workerSafe app =>
    let isolated := use.goal matches .isolated _
    let kind := if isolated then "isolated call" else "parallel worker"
    let effects ← if isolated then ctx.isolation.get else
      ctx.workers.elim (throw "missing worker effects") pure
    match effects.callEffect app.name app.types with
    | .safe =>
      if effects.external app.types then
        throw s!"{use.location}: {kind} '{app.name}' uses storage with an implicit native provider"
      -- Open type arguments can acquire an allocator or an opaque host
      -- representation even if the selected procedure never changes.
      if !ctx.isConcrete procedure && !app.types.isEmpty then return [fact use.goal]
      return []
    | .conditional =>
      if ctx.isConcrete procedure then throw s!"{use.location}: cannot establish {kind} safety for '{app.name}'"
      return [fact use.goal]
    | .excluded =>
      let reason := if isolated then "can fault, communicate or use a native provider"
        else "can fault or reach a foreign provider without the threadsafe contract"
      let policy := if isolated then CallPolicy.isolated else .concurrent
      let detail ← effects.explain program policy ⟨app.name,app.types⟩
      throw s!"{use.location}: {kind} '{app.name}' {reason}{detail}"
  | .disposeOnFault app ty =>
    match ctx.faults.callEffect app.name app.types with
    | .safe => return []
    | .excluded => properties .dispose ty
    | .conditional =>
      -- Closed callers must settle every live owner even if an imported
      -- summary cannot establish the concrete callee's effect.
      if ctx.isConcrete procedure then properties .dispose ty
      else return (guardedResidents program.records ty).map fun t => fact (.disposeOnFault app t)
  | .binding name args =>
    if program.methods.target? name args |>.isSome then return []
    -- A generic library can be linked to a policy supplied by its concrete client.
    if ctx.isConcrete procedure then
      discard <| (program.selectMethod ⟨name,args⟩).mapError fun e => s!"{use.location}: {e}"
      return []
    return [fact use.goal]

/-- Normalized direct uses and generic calls in one checked body. -/
structure Body where
  roots : List Fact
  calls : List (String × Call)

def indexCalls (edges : List (String × Call)) : Std.HashMap String (List Call) :=
  edges.foldr (fun (name,edge) index => index.insert name (edge :: index[name]?.getD [])) {}

def Graph.ofBodies (bodies : List Body) : Graph :=
  ⟨bodies.flatMap (·.roots), indexCalls (bodies.flatMap (·.calls))⟩

def Call.actuals (c : Call) : Predicate → List Predicate
  | .property k (.var n) =>
    c.bindings.filterMap fun (param,t) => if param == n then some (.property k t) else none
  | g => [g.subst c.bindings]

private def selection (p : Checked) (c : Call) (f : Fact) : Option Application :=
  if (p.methods.lookup f.procedure).any (·.hasDefault) then
    let declared : Bool := match f.use.goal with
      | .property k (.var n) => (p.findProc? f.procedure).any (fun q => (bounds q.decl).contains (k,n))
      | _ => false
    if declared then none else some ⟨f.procedure,c.bindings.map Prod.snd⟩
  else f.use.selectedBody.map (·.subst c.bindings)

def Call.forward (c : Call) (p : Context) (fact : Fact) : Result (List Fact) := do
  let body := selection p.program c fact
  return (← (c.actuals fact.use.goal).mapM fun goal =>
    reduce p c.caller ⟨goal, c.location, .call fact.procedure, body⟩).flatten

def Graph.consequences (g : Graph) (p : Context) (fact : Fact) : Result (List Fact) := do
  return (← (g.callers[fact.procedure]?.getD []).mapM (·.forward p fact)).flatten

private theorem sameConsequences (g : Graph) (p : Context) {a b : Fact}
    (same : a.semantic = b.semantic) : g.consequences p a = g.consequences p b := by
  obtain ⟨name,⟨goal,loc,origin,selected⟩⟩ := a
  obtain ⟨name',⟨goal',loc',origin',selected'⟩⟩ := b
  simp only [Fact.semantic,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rfl

private structure Seen (facts : List Fact) where
  set : Std.HashSet Fact
  exact : ∀ f, set.contains f = facts.contains f

private def Seen.add (seen : Seen fs) (f : Fact) : Seen (f :: fs) :=
  ⟨seen.set.insert f, fun x => by
    by_cases same : f = x <;> simp [Std.HashSet.contains_insert,List.contains_cons,seen.exact,same,Ne.symm]⟩

private abbrev Expanded (g : Graph) (p : Context) (key : Semantic) :=
  { children : List Fact // ∀ f : Fact, f.semantic = key → g.consequences p f = .ok children }

private abbrev Traversal (g : Graph) (p : Context) (pending visited : List Fact) :=
  { out : Result (List Fact) // ∀ fs, out = .ok fs →
    Analysis.Reachable.Scan (g.consequences p) pending visited fs }

private def expand (g : Graph) (p : Context) (f : Fact)
    (cache : Std.DHashMap Semantic (Expanded g p)) :
    Result (Expanded g p f.semantic × Std.DHashMap Semantic (Expanded g p)) := do
  if let some saved := cache.get? f.semantic then return (saved,cache)
  match h : g.consequences p f with
  | .error err => throw err
  | .ok children =>
    let item : Expanded g p f.semantic := ⟨children,fun x same => (sameConsequences g p same).trans h⟩
    return (item,cache.insert f.semantic item)

/-- Two source witnesses can establish the same obligation. Preserve both in
    discovery order and expand their shared semantic consequences once. -/
private def traverse (g : Graph) (p : Context) (pending visited : List Fact) (seen : Seen visited)
    (cache : Std.DHashMap Semantic (Expanded g p)) : Option (Traversal g p pending visited) := do
  match pending with
  | [] => return ⟨.ok visited.reverse,fun _ h => by cases h; exact .finish⟩
  | f :: rest =>
    if known : seen.set.contains f then
      let tail ← traverse g p rest visited seen cache
      return ⟨tail.val,fun fs ok => .skip ((seen.exact f) ▸ known) (tail.property fs ok)⟩
    else
      match expand g p f cache with
      | .error err => return ⟨.error err,fun _ impossible => by cases impossible⟩
      | .ok (value,cache) =>
        let tail ← traverse g p (value.val ++ rest) (f :: visited) (seen.add f) cache
        return ⟨tail.val,fun fs ok => .visit ((seen.exact f) ▸ Bool.eq_false_iff.mpr known)
          (value.property f rfl) (tail.property fs ok)⟩
partial_fixpoint

private def Graph.facts (g : Graph) (p : Context) : Result (List Fact) :=
  ((traverse g p g.roots [] ⟨{},fun _ => by simp⟩ {}).getD
    ⟨.error "",fun _ h => by cases h⟩).val

theorem Graph.facts_scan (g : Graph) (p : Context) (ok : g.facts p = .ok fs) :
    Analysis.Reachable.Scan (g.consequences p) g.roots [] fs :=
  ((traverse g p g.roots [] ⟨{},fun _ => by simp⟩ {}).getD
    ⟨.error "",fun _ h => by cases h⟩).property _ ok

private instance : Hashable (Sum Predicate Application) where
  hash
    | .inl p => mixHash 0 (hash p)
    | .inr a => mixHash 1 (hash a)

def Table.ofFacts (facts : List Fact) : Table :=
  Id.run do
    let mut rows : Table := {}
    let mut seen : Std.HashSet (String × Sum Predicate Application) := {}
    for f in facts do
      let key := (f.procedure,f.use.reported)
      unless seen.contains key do
        seen := seen.insert key
        rows := rows.alter f.procedure fun prior => some (f.use :: prior.getD [])
    return rows

def Graph.solve (g : Graph) (p : Context) : Result Table := do
  return Table.ofFacts (← g.facts p)

end Vive.Core.Requirements
