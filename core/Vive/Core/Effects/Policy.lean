-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Flow
import Vive.Core.Effects.Progress.Network

namespace Vive.Core.Effects

private def allowed (bound : String × Nat × List Nat) (e : Event) : Bool :=
  match e.resource with
  | .input i fields => e.label == bound.1 && i == bound.2.1 && bound.2.2.isPrefixOf fields
  | _ => false

private def describe (records : List Record) (args : List Slot) : Identity → String
  | .input i path => Id.run do
    let mut fields := [args[i]!.name]
    let mut ty := args[i]!.ty
    for index in path do
      let .named n ts := ty.referent | break
      let some r := records.find? (·.name == n) | break
      let some field := (r.fieldsAt ts)[index]? | break
      fields := field.name :: fields
      ty := field.ty
    return String.intercalate "." fields.reverse
  | _ => "unproven resource"

def check (ctx : Context) (call : ProcInstance) (policy : Policy) : Result Unit := do
  let target ← ctx.program.selectMethod call
  let q := ctx.procs.get! target.name
  let subst := q.decl.params.zip target.types
  let args := q.decl.args.map fun s => {s with ty := s.ty.subst subst}
  match policy with
  | .allows permissions =>
    let bounds ← permissions.mapM (resolve ctx.program.records args)
    if ctx.isolation.callEffect target.name target.types == .safe then return
    let f ← infer ctx call false
    for e in f.effects do
      unless bounds.any (allowed · e) do
        let reason := describe ctx.program.records args e.resource
        throw s!"effect '{e.label}' on {reason} is outside the permitted resources"
  | .deadlockFree =>
    if ctx.isolation.callEffect target.name target.types == .safe then return
    Progress.check (← infer ctx call)

end Vive.Core.Effects
