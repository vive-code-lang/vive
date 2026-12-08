-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! A local callable's visible names are sorted once. Its own formals
    shadow those names. An older callable can still need a hidden place
    underneath that shadow, so it receives a separate lexical name. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame (LocalCall CallMode)
open Surface.Frame.Closure (Capture)

structure Inherited where
  candidates : Array Capture := #[]
  aliases : Std.HashMap String String := {}
  calls : Std.HashMap String LocalCall := {}
  scope : Scope := {}

private def Inherited.offer (r : Inherited) (key actual ty : String) : Inherited :=
  let c : Capture := ⟨key, actual, if ty.isEmpty then "word" else ty, .read⟩
  {r with candidates := r.candidates.push c, aliases := r.aliases.insert actual key}

def inherited (s : Environment) (ctx : Context) (h : Surface.Frame.Logical.Header) (storage : List String := []) : Inherited := Id.run do
  let formals := Std.HashSet.ofList (h.declaration.procedure.get!.frame.formals.map (·.name))
  let shadow := fun key => formals.contains key || h.hides ctx.source.body.logical.get!.inputGroups key
  let names := (s.scope.declared.union s.implicitPlaces).toList.mergeSort
  let mut r : Inherited := {}
  let mut stem := ctx.privateStem.val
  for key in names do
    stem := reserve stem key
    if shadow key || s.scope.fieldNames.contains key then continue
    let actual := s.scope.names.bindings.getD key key
    if let some ty := s.types[actual]? then r := r.offer key actual ty
  -- A shadowed product needs an identifier-shaped root for its fields.
  -- Keep hidden roots out of the names available for implicit forwarding.
  r := {r with scope := {declared := Std.HashSet.ofList (r.candidates.toList.map (·.name))}}
  let includeRoot := fun (r : Inherited) slot =>
    if r.aliases.contains slot then r
    else r.offer (stem ++ "capture" ++ toString r.candidates.size) slot (ctx.source.environment.shapes.placeType? s.types slot).get!
  for (name, fn) in ctx.localCalls do
    let mut actuals := #[]
    for (slot, mode) in fn.actuals do
      r := includeRoot r slot
      actuals := actuals.push (r.aliases.get! slot, mode)
    r := {r with calls := r.calls.insert name {fn with actuals := actuals.toList}}
  for (key,path) in s.scope.fieldNames do
    if shadow key then continue
    let path := Surface.Frame.Closure.captureOwner path s.scope.names.place storage
    for actual in path.inputs do
      r := includeRoot r actual
    r := {r with scope := r.scope.bindPlace key (path.capture r.aliases.get!)}
  return r

def Inherited.enter (r : Inherited) (child : Environment) : Environment :=
  let keys := r.candidates.map (·.name)
  let types := child.types.insertMany (r.candidates.map fun c => (c.name, c.ty))
  {child with types, scope := r.scope, uses := {outer := Std.HashSet.ofList keys.toList}}

def Inherited.plan (r : Inherited) (uses : Requests) : CapturePlan := ⟨r.candidates.toList, uses⟩

end Vive.Compiler.Correspondence.Framed
