-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.Requirements.Predicate
import Vive.Core.CallEffects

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

instance : Hashable Fact := ⟨fun f => hash f.procedure⟩

abbrev Table := Std.HashMap String (List Use)

structure Graph where
  roots : List Fact := []
  callers : Std.HashMap String (List Call) := {}

structure Context where
  program : Checked
  faults : CallRestrictions
  procs : Std.HashMap String CheckedProc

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
  | .disposeOnFault app ty =>
    match ctx.faults.callEffect app.name app.types with
    | .safe => return []
    | .canFault => properties .dispose ty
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

def Table.ofFacts (facts : List Fact) : Table :=
  facts.foldl (init := {}) fun rows f =>
    rows.alter f.procedure fun prior =>
      let row := prior.getD []
      some (Use.insertReported row f.use)

def Graph.solve (g : Graph) (p : Context) : Result Table := do
  return Table.ofFacts (← Analysis.Reachable.reachableFromRoots g.roots (g.consequences p))

end Vive.Core.Requirements
