-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderFacts
import Vive.Compiler.Package.Image
import Vive.Compiler.Package.Promises.Families
import Vive.Core.IR.TypeTraversal

/-! Compare type requirements by the callers they admit. For each
    representation a literal can exclude it or bound the domain's endpoints. -/
namespace Vive.Compiler.Package.Promises
open Lean Core
open Requirements (IntegerLimit)

structure IntegerNeed where
  ty : Ty
  guards : List ProcInstance
  limit : IntegerLimit
  deriving DecidableEq, Hashable

namespace IntegerNeed

inductive Claim where
  | excluded | width | lower (atMost : Int) | upper (atLeast : Int)

def claims (r : IntRep) : IntegerLimit → List Claim
  | .width => [.width]
  | .unrestricted => [.width,.lower r.lower,.upper r.upper]
  | .operand n => if (IntDomain.full r).contains n then [] else [.excluded]
  | .stored n => if (IntDomain.full r).contains n then [.lower n,.upper n] else [.excluded]

def Claim.implies : Claim → Claim → Bool
  | .excluded, _ | .width, .width => true
  | .lower a, .lower b => a ≤ b
  | .upper a, .upper b => b ≤ a
  | _, _ => false

def reps : List IntRep :=
  ([.u8,.u16,.u32,.u64] : List IR.WordWidth).flatMap fun w => [⟨false,w⟩,⟨true,w⟩]

def applies (old need : IntegerNeed) :=
  old.ty == need.ty && old.guards.all need.guards.contains

/-- Different stored values can supply the two endpoints. Every guard
    of a prior requirement must hold whenever the new demand applies. -/
def covered (old : List IntegerNeed) (need : IntegerNeed) : Bool :=
  let relevant := old.filter (·.applies need)
  reps.all fun r => (claims r need.limit).all fun c =>
    relevant.any fun a => (claims r a.limit).any (·.implies c)

end IntegerNeed

def guarded (goal : Json) (defaults : List ProcInstance) : Json :=
  if defaults.isEmpty then goal
  else Json.mkObj [("goal",goal),("when",unique (defaults.map toJson))]

private def localParams (name : String) (arity : Nat) :=
  (List.range arity).map fun i => s!"{name}#{i}"

def bindingScope (name : String) (arity : Nat) : ProcInstance :=
  ⟨name,(localParams name arity).map Ty.var⟩

/-- A scoped equality in the binding's conditions, not a selectable
    procedure. The left operand can contain local parameters. -/
def bindingEquality (scope : ProcInstance) := scope.name ++ "#same"

def bindingGoal (call : ProcInstance) : Json :=
  Json.mkObj [("binding",Json.mkObj [("method",toJson call.name),("types",toJson call.types)])]

def withoutDestinations (i : Option Nat) := Json.mkObj [("withoutDestinations",toJson i)]

inductive Need where
  | loan (parameter : Option Nat) (roles : Option (List ReadTrigger))
  | limit (need : IntegerNeed)
  | property (kind : Requirements.Property) (ty : Ty) (guards : List ProcInstance)
  | binding (call : ProcInstance) (guards : List ProcInstance)
  deriving DecidableEq, Hashable

namespace Need

def read? (j : Json) : Option Need := do
  let (goal,guards) ← match j.getObjVal? "when" with
    | .ok apps => do pure (← (j.getObjVal? "goal").toOption, ← (fromJson? apps).toOption)
    | .error _ => pure (j,[])
  if let .ok app := goal.getObjVal? "binding" then
    let name ← (app.getObjValAs? String "method").toOption
    let types ← (app.getObjValAs? (List Ty) "types").toOption
    return .binding ⟨name,types⟩ guards
  unless (goal.getObjVal? "property").isOk || (goal.getObjVal? "integerLimit").isOk do
    let index ← (j.getObjVal? "withoutDestinations").toOption
    let k ← (fromJson? index).toOption
    let roles ← match j.getObjVal? "ifChecked" with
      | .ok xs => some <$> (fromJson? xs).toOption
      | .error _ => pure none
    return .loan k roles
  match ← (fromJson? (α := Requirements.Predicate) goal).toOption with
  | .integerLimit ty lim => return .limit ⟨ty,guards,lim⟩
  | .property k ty => return .property k ty guards
  | _ => none

def partition (xs : Array Json) : Json × List Need :=
  let (other,typed) := xs.foldl (init := (#[],[])) fun (other,typed) j =>
    match read? j with
    | none => (other.push j,typed)
    | some need => (other,need :: typed)
  (.arr other,typed)

def limit? : Need → Option IntegerNeed
  | .limit n => some n
  | _ => none

def provides (prior next : Requirements.Property) : Bool :=
  decide (prior = next ∨
    (prior = .integer ∨ prior = .floating) ∧ (next = .duplicate ∨ next = .forget) ∨
    prior = .integer ∧ (next = .key ∨ next = .order) ∨
    prior = .key ∧ next = .order)

def applies (prior next : Option (List ReadTrigger)) : Bool :=
  prior.all fun scope => next.any fun roles => scope.all roles.contains

/-- Each entry application fixes one position of the local binder.
    Adding a default guard can name another position without changing
    the evidence already present for the first. -/
private def coordinates (guards : List ProcInstance) : List (Ty × Ty) × List ProcInstance := Id.run do
  if guards.tail.isEmpty then return ([],guards)
  for scope in guards do
    let names := localParams scope.name scope.types.length
    unless scope.types == names.map Ty.var do continue
    let field? := fun (g : ProcInstance) => do
      if g.name == bindingEquality scope then
        let [term,operand] := g.types | none
        guard (term.anyTerm scope.types.contains && !operand.anyTerm scope.types.contains)
        return (term,operand)
      guard (g.name == scope.name && g.types.length == names.length)
      let [field] := (scope.types.zip g.types).filter (fun (a,b) => a != b) | none
      -- A local reference in a recursive default is not an assignment.
      guard (!field.2.anyTerm scope.types.contains)
      return field
    return guards.foldl (init := ([],[])) fun (fields,conditions) g =>
      match field? g with
      | some field => (field :: fields,conditions)
      | none => (fields,g :: conditions)
  return ([],guards)

structure BindingView where
  conditions : List ProcInstance
  equations : TypeBindings.Env

def bindingView? (guards : List ProcInstance) : Option BindingView := do
  let (fields,conditions) := coordinates guards
  return ⟨conditions,← Families.basis? fields⟩

def resolved : TypeBindings.Env → TypeBindings.Env
  | [] => []
  | (n,t) :: rest =>
    let tail := resolved rest
    (n,t.subst tail) :: tail

def retained (actual : TypeBindings.Env) (binding : String × Ty) : Bool :=
  binding.2.subst actual == (Ty.var binding.1).subst actual

/-- Only the selected rule supplies equations. Check the prior rule's
    written evidence against that substitution, never unify the two goals
    to make them agree. This also keeps condition-only operands pinned. -/
def BindingView.covers (old next : BindingView) (prior call : ProcInstance) : Bool :=
  let actual := resolved next.equations
  let selected := next.conditions.map (·.subst actual)
  old.conditions.all (fun guard => selected.contains (guard.subst actual)) &&
    old.equations.all (retained actual) && prior.subst actual == call.subst actual

def bindingCovered (prior : ProcInstance) (hs : List ProcInstance) (call : ProcInstance)
    (gs : List ProcInstance) : Bool :=
  (prior == call && hs == gs) || (bindingView? hs).any fun old =>
    (bindingView? gs).any fun next => old.covers next prior call

def covered (old : List Need) : Need → Bool
  | .loan k gs =>
    -- A scalar or a prior loan requires plain storage. If the new checks
    -- require a destination there, no earlier substitution can trigger them.
    let covers := fun i => some i == k || applies (some [.storage i]) gs
    old.any (fun
      | .loan j hs => applies hs gs && j.all covers
      | _ => false) || (gs.getD []).any fun
        | .scalar i => covers i
        | _ => false
  | .limit n => IntegerNeed.covered (old.filterMap limit?) n
  | .binding call gs => old.any fun
    | .binding prior hs => bindingCovered prior hs call gs
    | _ => false
  | .property k t gs => old.any fun
    | .property p u hs => t == u && provides p k && hs.all gs.contains
    | _ => false

def describe : Need → Json
  | .loan k gs => gs.elim (withoutDestinations k) fun roles => toJson (ConditionalRead.mk roles k)
  | .limit n => guarded (toJson (Requirements.Predicate.integerLimit n.ty n.limit)) n.guards
  | .property k t gs => guarded (toJson (Requirements.Predicate.property k t)) gs
  | .binding call gs => guarded (bindingGoal call) gs

def check (old current : List Need) (message : String) : Result _root_.Unit :=
  let known := Std.HashSet.ofList old
  current.forM fun n => do
    unless known.contains n || covered old n do
      throw (message ++ n.describe.compress)

end Need
end Vive.Compiler.Package.Promises
