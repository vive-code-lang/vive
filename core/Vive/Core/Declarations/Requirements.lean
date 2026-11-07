-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Graph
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
  | .buf t | .slots t | .compact t | .ref t | .slice t => v.visibleType t
  | _ => true

private def RequirementView.visible (v : RequirementView) (app : Application) : Bool :=
  v.procedures[app.name]?.any (fun p => !p.isPrivate || v.origin == some p.origin) &&
    app.types.all v.visibleType

private def forward (site duty : Use) (bindings : List (String × Ty)) : Use :=
  {site with goal := duty.goal.subst bindings
             selectedBody := duty.selectedBody.map fun a => {a with types := a.types.map (·.subst bindings)}}

/-- Visit each receiver application once per public declaration. Seeing the same
    implementation again with different arguments can require further concrete
    specialization. Its public caller is the name the client can actually check. -/
private partial def RequirementView.expose (v : RequirementView) (root : Application)
    (path : List String) (u : Use) : StateM (Std.HashSet ProcInstance) (List Use) := do
  let deferred := fun app => [{u with selectedBody := some (if v.visible app then app else root)}]
  if let some app := u.selectedBody then return deferred app
  match u.goal with
  | .property kind ty =>
    if let some params := kind.parameters v.records ty then
      return params.map fun n => {u with goal := .property kind (.var n)}
    return if v.visibleType ty then [u] else deferred root
  | .binding name types =>
    let app := Application.mk name types
    if let some choices := v.methods.lookup name then
      if (choices.targets.lookup types).isSome then return []
      if let some target := choices.fixedReceiver? types then
        let inst := ProcInstance.mk target types.tail
        if (← get).contains inst then return []
        if path.contains target then return deferred root
        let some impl := v.procedures[target]? | return deferred app
        modify (·.insert inst)
        let bindings := impl.params.zip inst.types
        let duties := (v.rows[target]?.getD []).reverse
        return (← duties.mapM fun duty => v.expose root (target :: path) (forward u duty bindings)).flatten
      if (choices.receiverTarget? types).isSome then return deferred app
    return if v.visible app then [u] else deferred root

def RequirementView.forProcedure (v : RequirementView) (name : String) (d : Proc) : List Use := Id.run do
  let uses := (v.rows[d.name]?.getD []).reverse
  -- The inference graph has already reduced ordinary type properties.
  if v.methods.isEmpty || !uses.any (fun u => u.selectedBody.isSome || u.goal matches .binding ..) then return uses
  let root := Application.mk name (d.params.map Ty.var)
  let projected := (uses.mapM (v.expose root [])).run' {}
  return (projected.flatten.foldl Use.insertReported []).reverse

end Vive.Core.Declarations
