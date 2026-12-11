-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Callees
import Vive.Core.Requirements.Uses
import Vive.Core.TypeBindings

/-! Project the duties of a public generic after substituting the types supplied
    by its forwarding calls. Concrete admission still selects the actual body. -/
namespace Vive.Core.Declarations

open Requirements (Use Application Table)

structure RequirementView where
  methods : MethodTable
  rows : Table
  procedures : Std.HashMap String Proc
  records : List Record
  origin : Option String

private partial def RequirementView.visibleType (v : RequirementView) : Ty → Bool
  | .named name args =>
    !(v.records.find? (·.name == name)).any (fun r => r.isPrivate && v.origin != some r.origin) &&
      args.all v.visibleType
  | .view _ t | .array _ t | .destinations t | .destination t | .cell t | .buf t | .slots t | .compact t | .ref t | .slice t => v.visibleType t
  | _ => true

private def RequirementView.visible (v : RequirementView) (app : Application) : Bool :=
  v.procedures[app.name]?.any (fun p => !p.isPrivate || v.origin == some p.origin) &&
    app.types.all v.visibleType

private def forward (site duty : Use) (bindings : List (String × Ty)) : Use :=
  {site with goal := duty.goal.subst bindings
             selectedBody := duty.selectedBody.map (·.subst bindings)}

/-- Visit each receiver application once per public declaration. Seeing the same
    implementation again with different arguments can require further concrete
    specialization. Its public caller is the name the client can actually check. -/
private partial def RequirementView.expand (v : RequirementView) (root : Application)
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
  | .binding name types =>
    let app := Application.mk name types
    if let some choices := v.methods.lookup name then
      if (choices.targets.lookup types).isSome then return []
      let receiver := (choices.fixedReceiver? types).map (·,types.tail)
      if let some (target,args) := receiver <|> choices.familyTarget? types then
        let inst := ProcInstance.mk target args
        if (← get).contains inst then return []
        if path.contains target then return deferred root
        let some impl := v.procedures[target]? | return deferred app
        modify (·.insert inst)
        let bindings := impl.params.zip inst.types
        let duties := (v.rows[target]?.getD []).reverse
        return (← duties.mapM fun duty => v.expand root (target :: path) (forward u duty bindings)).flatten
      if (choices.receiverTarget? types).isSome then return deferred app
    return [u]

private def RequirementView.publish (v : RequirementView) (root : Application) (u : Use) : Use :=
  let accessible := match u.selectedBody with
    | some app => v.visible app
    | none => match u.goal with
      | .property _ ty | .bytePlain ty => v.visibleType ty
      | .binding name ts => v.visible ⟨name, ts⟩
      | .workerSafe app | .isolated app | .restricted app _ | .sharedBank app _ => v.visible app
      | .disposeOnFault app ty => v.visible app && v.visibleType ty
  if accessible then u else {u with selectedBody := some root}

def RequirementView.forProcedure (v : RequirementView) (name : String) (d : Proc) : List Use := Id.run do
  let uses := (v.rows[d.name]?.getD []).reverse
  -- The inference graph has already reduced ordinary type properties.
  if uses.all (fun u => u.selectedBody.isNone && u.goal matches .property ..) then return uses
  let root := Application.mk name (d.params.map Ty.var)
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

end Vive.Core.Declarations
