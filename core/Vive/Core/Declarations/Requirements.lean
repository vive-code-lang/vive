-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Core.Requirements.Predicate
import Vive.Core.Requirements.Uses
import Vive.Core.TypeBindings
import Vive.Core.IR.TypeTraversal

/-! Project the duties of a public generic after substituting the types supplied
    by its forwarding calls. Concrete admission still selects the actual body. -/
namespace Vive.Core.Declarations

open Requirements (Use Table)

/-- Spellings that resolve to the given procedure in the requesting module. -/
structure LocalNames where
  origin : String
  names : Std.HashMap String String

structure RequirementView where
  methods : MethodTable
  rows : Table
  procedures : Std.HashMap String Proc
  records : List Record
  caller : Option LocalNames

private def RequirementView.visibleType (v : RequirementView) (t : Ty) : Bool :=
  !t.anyTerm fun
    | .named n _ => (v.records.find? (·.name == n)).any (fun r => r.isPrivate && !v.caller.any (·.origin == r.origin))
    | _ => false

private def RequirementView.visible (v : RequirementView) (app : ProcInstance) : Bool :=
  let callable := match v.caller with
    | some local_ => local_.names.contains app.name
    | none => v.procedures[app.name]?.any (!·.isPrivate)
  callable && app.types.all v.visibleType

private def forward (site duty : Use) (bindings : List (String × Ty)) : Use :=
  {site with goal := duty.goal.subst bindings
             selectedBody := duty.selectedBody.map (·.subst bindings)}

/-- Visit each receiver application once per public declaration. Seeing the same
    implementation again with different arguments can require further concrete
    specialization. Its public caller is the name the client can actually check. -/
private partial def RequirementView.expand (v : RequirementView) (root : ProcInstance)
    (path : List String) (u : Use) : StateM (Std.HashSet ProcInstance) (List Use) := do
  let deferred := fun app => [{u with selectedBody := some app}]
  if u.selectedBody.isSome then return [u]
  match u.goal with
  | .property kind ty =>
    if let some params := kind.parameters v.records ty then
      return params.map fun n => {u with goal := .property kind (.var n)}
    return [u]
  | .bytePlain _ | .workerSafe _ | .isolated _ | .restricted .. | .sharedBank .. => return [u]
  | .disposeOnFault app ty =>
    return (Requirements.guardedResidents v.records ty).map fun t => {u with goal := .disposeOnFault app t}
  | .binding app =>
    if let some choices := v.methods.lookup app.name then
      match choices.choose app.types ProcedureBindings.fixedReceiver? with
      | .exact _ => return []
      | .forward inst =>
        if (← get).contains inst then return []
        if path.contains inst.name then return deferred root
        let some impl := v.procedures[inst.name]? | return deferred app
        modify (·.insert inst)
        let bindings := impl.params.zip inst.types
        let duties := (v.rows[inst.name]?.getD []).reverse
        return (← duties.mapM fun duty => v.expand root (inst.name :: path) (forward u duty bindings)).flatten
      | .missing => if (choices.receiverTarget? app.types).isSome then return deferred app
      | .original => pure ()
    return [u]

private def RequirementView.publish (v : RequirementView) (root : ProcInstance) (u : Use) : Use :=
  let accessible := match u.selectedBody with
    | some app => v.visible app
    | none => match u.goal with
      | .property _ ty | .bytePlain ty => v.visibleType ty
      | .binding app | .workerSafe app | .isolated app | .restricted app _ | .sharedBank app _ => v.visible app
      | .disposeOnFault app ty => v.visible app && v.visibleType ty
  if accessible then u else {u with selectedBody := some root}

private def RequirementView.duties (v : RequirementView) (d : Proc) : List Use := Id.run do
  let uses := (v.rows[d.name]?.getD []).reverse
  -- The inference graph has already reduced ordinary type properties.
  if uses.all (fun u => u.selectedBody.isNone && u.goal matches .property ..) then return uses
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

def RequirementView.forProcedure (v : RequirementView) (d : Proc) : List Use :=
  let row := v.duties d
  match v.caller with
  | none => row
  | some local_ => row.map (·.rename fun n => local_.names[n]?.getD n)

end Vive.Core.Declarations
