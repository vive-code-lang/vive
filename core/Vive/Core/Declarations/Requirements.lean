-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Analysis.Unique
import Vive.Core.Declarations.Names
import Vive.Core.Instantiation.Reader
import Vive.Core.Instantiation.Selection
import Vive.Core.Requirements.Predicate
import Vive.Core.Requirements.Uses
import Vive.Core.TypeBindings
import Vive.Core.IR.TypeTraversal
import Vive.Source.Reachable

/-! Project the duties of a public generic after substituting the types supplied
    by its forwarding calls. Concrete admission still selects the actual body. -/
namespace Vive.Core.Declarations

open Requirements (Use Table)

/-- Spellings that resolve to the given procedure in the requesting module. -/
structure LocalNames where
  origin : Option String
  names : Std.HashMap String String
  /-- Nominal identities published in the source files supplying method choices. -/
  publicTypes? : Option Source.Reachable.Paths := none

structure RequirementView where
  methods : Analysis.Associations String ProcedureBindings
  rows : Table
  procedures : Std.HashMap String Proc
  records : List Record
  caller : Option LocalNames

private def RequirementView.visibleType (v : RequirementView) (t : Ty) : Bool :=
  let published := (v.caller.bind (·.publicTypes?)).all fun names => (typeReferences [t]).all names.contains
  published && !t.anyTerm fun
    | .named n _ => (v.records.find? (·.name == n)).any (fun r => r.isPrivate && v.caller.bind (·.origin) != some r.origin)
    | _ => false

private def RequirementView.visible (v : RequirementView) (app : ProcInstance) : Bool :=
  let callable := match v.caller with
    | some local_ => local_.names.contains app.name
    | none => v.procedures[app.name]?.any (!·.isPrivate)
  callable && app.types.all v.visibleType

private def forward (site duty : Use) (bindings : List (String × Ty)) : Use :=
  {duty.subst bindings with location := site.location, origin := site.origin}

private noncomputable def remaining (v : RequirementView) (path : List String) :=
  v.procedures.keys.filter (!path.contains ·)

private theorem forward_lt (v : RequirementView) (fresh : ¬path.contains name)
    (hit : v.procedures[name]? = some impl) :
    (remaining v (name :: path)).length < (remaining v path).length := by
  have sub : remaining v (name :: path) = (remaining v path).filter (· != name) := by
    simp only [remaining,List.filter_filter,List.contains_cons,Bool.not_or,bne]
  rw [sub,List.length_filter_lt_length_iff_exists]
  refine ⟨name,?_,by simp⟩
  simpa [remaining,Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,
        Std.HashMap.contains_eq_isSome_getElem?,hit] using fresh

/-- Visit each receiver application once per public declaration. Seeing the same
    implementation again with different arguments can require further concrete
    specialization. Its public caller is the name the client can actually check. -/
private def RequirementView.expand (v : RequirementView) (root : ProcInstance)
    (path : List String) (u : Use) : StateM (Std.HashSet ProcInstance) (List Use) := do
  let deferred := fun app => [{u with selectedBodies := [app]}]
  if u.selectedBody.isSome then return [u]
  match u.goal with
  | .property kind ty =>
    if let some params := kind.parameters v.records ty then
      return params.map fun n => {u with goal := .property kind (.var n)}
    return [u]
  | .integerLimit .. | .bytePlain _ | .workerSafe _ | .isolated _ | .restricted .. | .sharedBank .. => return [u]
  | .disposeOnFault app ty =>
    return (Requirements.guardedResidents v.records ty).map fun t => {u with goal := .disposeOnFault app t}
  | .binding app =>
    if let some choices := v.methods.lookup app.name then
      match choices.choose app.types ProcedureBindings.fixedReceiver? with
      | .exact _ => return []
      | .forward inst =>
        if (← get).contains inst then return []
        if _fresh : path.contains inst.name then return deferred root
        else match _found : v.procedures[inst.name]? with
          | none => return deferred app
          | some impl =>
            modify (·.insert inst)
            let bindings := impl.params.zip inst.types
            let duties := (v.rows[inst.name]?.getD []).reverse
            return (← duties.mapM fun duty => v.expand root (inst.name :: path) (forward u duty bindings)).flatten
      | .missing => if (choices.receiverTarget? app.types).isSome then return deferred app
      | .original => pure ()
    return [u]
termination_by (remaining v path).length
decreasing_by exact forward_lt v _fresh _found

private def RequirementView.publish (v : RequirementView) (root : ProcInstance) (u : Use) : Use :=
  let accessible := match u.selectedBody with
    | some app => v.visible app
    | none => match u.goal with
      | .property _ ty | .integerLimit ty _ | .bytePlain ty => v.visibleType ty
      | .binding app | .workerSafe app | .isolated app | .restricted app _ | .sharedBank app _ => v.visible app
      | .disposeOnFault app ty => v.visible app && v.visibleType ty
  if accessible then u else {u with selectedBodies := [root]}

private def RequirementView.duties (v : RequirementView) (d : Proc) : List Use := Id.run do
  let uses := (v.rows[d.name]?.getD []).reverse
  -- The solver leaves only parameter obligations for these two predicates.
  if uses.all (fun u => u.selectedBodies.isEmpty && u.goal matches .property .. | .integerLimit ..) then return uses
  let root := ProcInstance.mk d.name (d.params.map Ty.var)
  let expanded := ((uses.mapM (v.expand root [])).run' {}).flatten
  let drops := expanded.filterMap fun u => match u.selectedBody, u.goal with
    | none, .property .dispose t => some t | _, _ => none
  -- These stronger requirements imply the absence of faults. Keep the
  -- disposal evidence in the solver but omit impossible duties from the API.
  let safe := Std.HashSet.ofList <| expanded.filterMap fun u => match u.selectedBody, u.goal with
    | none, .workerSafe app | none, .isolated app | none, .restricted app _ => some app
    | _, _ => none
  let rows := expanded.filterMap fun u => match u.selectedBody, u.goal with
    | none, .disposeOnFault app t => if drops.contains t || safe.contains app then none else some (v.publish root u)
    | _, _ => some (v.publish root u)
  return (rows.foldl Use.insertReported []).reverse

def parameterBound (d : Proc) (uses : List Use) (kind : TypeBound) (n : String) :=
  d.bounds.contains (kind,n) || uses.any fun u =>
    u.selectedBody.isNone && u.goal == .property (Requirements.propertyOf kind) (.var n)

def RequirementView.forProcedure (v : RequirementView) (d : Proc) : List Use :=
  let uses := v.duties d
  let row := uses.filter fun u => match u.selectedBody, u.goal with
    | none, .property .order (.var n) => !parameterBound d uses .key n
    | _, _ => true
  match v.caller with
  | none => row
  | some local_ => row.map (·.rename fun n => local_.names[n]?.getD n)

private def serves (types : Source.Reachable.Paths) (b : ProcedureBindings) :=
  let receiver := fun (t : Ty) => match t with | .named n _ => types.contains n | _ => false
  b.targets.any (·.1.head?.any receiver) || b.receivers.any (receiver ·.1) || b.families.any (types.contains ·.1)

abbrev DefaultSelections := Std.HashMap String (List ProcInstance)

/-- A default body can have no type requirements while an override can
    make a worker unsafe. Preserve the actual selection through ordinary
    forwarding calls. Each implementation describes its own selections. -/
def RequirementView.defaultSelections (v : RequirementView) (roots : List String) (methods : MethodTable)
    (sites : String → List (String × List Ty)) : DefaultSelections := Id.run do
  unless methods.any (·.2.hasDefault) do return {}
  let forward := fun (a : ProcInstance) => (v.procedures[a.name]?).elim [] fun d =>
    if (v.methods.lookup a.name).isSome then [] else ProcInstance.atSites (sites a.name) (d.params.zip a.types)
  -- Admission checked finite specialization. Visit swapped arguments on
  -- recursive calls, then reuse this symbolic result for each caller.
  let choices := v.procedures.map fun n d => Thunk.mk fun _ =>
    let app := ProcInstance.mk n (d.params.map Ty.var)
    let called := (app.reachableFrom fun a => .ok (forward a)).toOption.getD []
    called.filter fun a => (v.methods.lookup a.name).any (·.hasDefault)
  let workers := roots ++ methods.flatMap fun (name,b) => name :: b.implementations
  let mut out := {}
  for name in Std.HashSet.ofList workers do
    let apps := (sites name).flatMap fun (n,ts) =>
      (choices[n]?).elim [] fun calls => calls.get.map (·.subst (v.procedures[n]!.params.zip ts))
    unless apps.isEmpty do out := out.insert name apps
  return out

/-- Keep the instantiated selection keys before public spelling or a private
    implementation reduces the obligation to a check of the enclosing call. -/
def RequirementView.applications (v : RequirementView) (name : String)
    (defaults : DefaultSelections := {}) : List ProcInstance :=
  let direct := defaults.getD name []
  let selected := Std.HashSet.ofList direct
  Analysis.unique <| direct ++ (v.rows.getD name []).flatMap fun u =>
    -- The default owns its guarded selections. Attributing them here
    -- would hide a new unconditional call to the same inner method.
    if u.selectedBody.any selected.contains then [] else
    let chosen := u.selectedBodies
    match u.goal with
    | .binding a | .workerSafe a | .isolated a | .restricted a _ | .sharedBank a _ | .disposeOnFault a _ =>
      a :: chosen
    | _ => chosen

/-- A public generic or a nominal receiver can bring implementations into
    scope without re-exporting the method. Follow the original duties since
    projection can discharge an exact binding. -/
def RequirementView.requiredBindings (v : RequirementView) (roots : List String)
    (types : Source.Reachable.Paths := {}) (defaults : DefaultSelections := {}) : List (Proc × ProcedureBindings) := Id.run do
  let selected := Std.HashSet.ofList roots
  let mut pending := roots
  let mut edges : Source.Reachable.Imports := {}
  for (name,d) in v.procedures do
    let calls := (v.applications name defaults).map (·.name)
    let choices := v.methods.lookup name
    if !d.isPrivate && choices.any (serves types) then pending := name :: pending
    edges := edges.insert name (choices.elim calls (·.implementations ++ calls))
  return (Source.Reachable.visit edges {} pending).toList.filterMap fun name => do
    guard (!selected.contains name)
    return (← v.procedures[name]?,← v.methods.lookup name)

end Vive.Core.Declarations
