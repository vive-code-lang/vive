-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs
import Vive.Surface.Frame.Closure.Scope

/-! A local callable's own formals shadow the visible names.
    An older callable can still need a hidden place
    underneath that shadow, so it receives a separate lexical name. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame (LocalCall CallMode)
open Surface.Frame.Closure (Binding Candidates)

structure Inherited where
  candidates : Candidates := {}
  outer : Std.HashSet String := {}
  calls : Std.HashMap String LocalCall := {}
  scope : Scope := {}
  targets : Surface.Frame.Callables := {}

def inherited (s : Environment) (ctx : Context) (b : Binding) (h : Surface.Frame.Logical.Header) (storage : List String := [])
    (bindings : Surface.Frame.Closure.WorkerBindings := {})
    (receiver? : Option (Receiver × List Surface.Frame.Closure.Capture) := none) : Surface.Frame.Logical.Header × Inherited :=
  let formals := Std.HashSet.ofList (h.declaration.procedure.get!.frame.formals.map (·.name))
  let shadow := fun key => formals.contains key || h.hides ctx.source.body.logical.inputGroups key
  let visible := s.scope.declared.toArray
  let names := s.scope.names
  let enclosing : Surface.Frame.Closure.Enclosing :=
    ⟨visible,names.bindings,names.place,s.scope.fieldNames,names.projections,s.types,ctx.source.environment.shapes,ctx.localCalls⟩
  let groups := b.groups? ctx.calls ctx.writtenEntry
  let inputs := enclosing.inputs shadow storage bindings.aliases groups b.spec.isSome
  let (inputs,h) := receiver?.elim (inputs,h) fun (env,xs) => inputs.onReceiver env xs h b.fn.toSite
  let projections := inputs.projections.insertMany h.inputGroups.members
  let scope : Scope := {declared := inputs.visible.union formals, names := {projections}, ambient := s.scope.ambient}
  let scope := inputs.fields.foldl (fun acc (alias,path) => acc.bindPlace alias path) scope
  let h := Surface.Frame.Closure.capturedLoans h inputs.fields
  let targets := Surface.Frame.Closure.workerCalls ctx.calls b h ctx.source.environment.shapes shadow bindings
  (h,⟨inputs.captures,inputs.outer,inputs.calls,scope,targets⟩)

def Inherited.enter (r : Inherited) (child : Environment) : Environment :=
  let types := Surface.Frame.Closure.captureTypes child.types r.candidates.all
  {child with types, scope := {r.scope with ambient := child.scope.ambient}, uses := {outer := r.outer}}

def Inherited.plan (r : Inherited) (ctx : Context) (uses : Requests) : CapturePlan :=
  let modes := r.candidates.modes ctx.calls ctx.source.declaration.header.file uses.modes
  ⟨r.candidates.inOrder r.candidates.all,{uses with modes}⟩

end Vive.Compiler.Correspondence.Framed
