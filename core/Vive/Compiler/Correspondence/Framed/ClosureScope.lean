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

def inherited (s : Environment) (calls : Std.HashMap String LocalCall) (sig : Source.Signature) : Inherited := Id.run do
  let formals := sig.formals.map (·.name)
  let names := (s.scope.declared.union s.implicitPlaces).toList.mergeSort
  let mut r : Inherited := {}
  for key in names do
    if formals.contains key || s.scope.fieldNames.contains key then continue
    let actual := s.scope.names.bindings.getD key key
    if let some ty := s.types[actual]? then r := r.offer key actual ty
  for (name, fn) in calls do
    let mut actuals := #[]
    for (slot, mode) in fn.actuals do
      if !r.aliases.contains slot then
        r := r.offer s!"(hidden {r.candidates.size})" slot (s.types.get! slot)
      actuals := actuals.push (r.aliases.get! slot, mode)
    r := {r with calls := r.calls.insert name {fn with actuals := actuals.toList}}
  for (key,_) in s.scope.fieldNames do
    if formals.contains key then continue
    let root :: fields := (s.scope.names.place key).splitOn "." | continue
    if !r.aliases.contains root then
      r := r.offer s!"(hidden {r.candidates.size})" root (s.types.get! root)
    r := {r with scope := r.scope.bindField key (r.aliases.get! root) fields}
  return r

def Inherited.enter (r : Inherited) (child : Environment) : Environment :=
  let keys := r.candidates.map (·.name)
  let types := child.types.insertMany (r.candidates.map fun c => (c.name, c.ty))
  {child with types, scope := r.scope, uses := {outer := Std.HashSet.ofList keys.toList}
              implicitPlaces := child.implicitPlaces.insertMany keys}

def Inherited.plan (r : Inherited) (uses : Requests) : CapturePlan := ⟨r.candidates.toList, uses⟩

end Vive.Compiler.Correspondence.Framed
