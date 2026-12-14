-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs
import Vive.Surface.Frame.Closure.Scope

/-! A local callable's visible names are sorted once. Its own formals
    shadow those names. An older callable can still need a hidden place
    underneath that shadow, so it receives a separate lexical name. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame (LocalCall CallMode)
open Surface.Frame.Closure (Capture)

structure Inherited where
  candidates : Array Capture := #[]
  outer : Std.HashSet String := {}
  calls : Std.HashMap String LocalCall := {}
  scope : Scope := {}
  targets : Surface.Frame.Callables := {}

def inherited (s : Environment) (ctx : Context) (site : Surface.Site) (h : Surface.Frame.Logical.Header) (storage : List String := [])
    (aliases : List (String × Surface.NamedPlace) := []) : Surface.Frame.Logical.Header × Inherited :=
  let formals := Std.HashSet.ofList (h.declaration.procedure.get!.frame.formals.map (·.name))
  let shadow := fun key => formals.contains key || h.hides ctx.source.body.logical.inputGroups key
  let visible := s.scope.declared.toList.mergeSort
  let names := s.scope.names
  let enclosing : Surface.Frame.Closure.Enclosing :=
    ⟨visible,fun n => names.bindings.getD n n,names.place,s.scope.fieldNames,names.projections,s.types,ctx.source.environment.shapes,ctx.localCalls⟩
  let inputs := enclosing.inputs shadow storage aliases
  let projections := inputs.projections.insertMany h.inputGroups.members
  let scope : Scope := {declared := formals.union inputs.visible, names := {projections}}
  let scope := inputs.fields.foldl (fun acc (alias,path) => acc.bindPlace alias path) scope
  let h := Surface.Frame.Closure.capturedLoans h inputs.fields
  let targets := Surface.Frame.Closure.workerCalls ctx.calls site h ctx.source.environment.shapes shadow aliases
  (h,⟨inputs.captures,inputs.outer,inputs.calls,scope,targets⟩)

def Inherited.enter (r : Inherited) (child : Environment) : Environment :=
  let types := Surface.Frame.Closure.captureTypes child.types r.candidates
  {child with types, scope := r.scope, uses := {outer := r.outer}}

def Inherited.plan (r : Inherited) (uses : Requests) : CapturePlan := ⟨r.candidates.toList, uses⟩

end Vive.Compiler.Correspondence.Framed
