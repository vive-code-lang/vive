-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Analysis.Postorder

/-! Reconstructing a stationary resident after a terminal unwind cannot
    allocate, invoke a provider, or depend on the bytes of the old value. -/
namespace Vive.Core.Foreign

inductive PlaceStep where
  | field (ty : Ty) (index : Nat)
  | each (count : Nat)

abbrev EmptyWrites := List (List PlaceStep × Int)

private def emptyFields (records : List Record) (ty : Ty) : Result (List (PlaceStep × Ty × Option Int)) := do
  let missing := fun _ : Unit => s!"region edit can fault but '{ty.spelling}' has no structural empty value"
  match ty with
  | .boolean | .word | .octet | .fp _ | .buf _ | .slots _ => return []
  | .integer d =>
    unless d.storage.contains 0 do throw (missing ())
    return []
  | .array count e => return if count == 0 then [] else [(.each count,e,none)]
  | .named name args =>
    let some r := findDecl? records Record.name name | throw (missing ())
    if r.isResource || r.isHostOwned || r.isHostView || !r.vtable.isEmpty || r.anchor.isSome ||
        r.pairedFields.isSome || r.allocator.isSome || ((r.isPrivate || r.disposer.isSome) && r.emptyValue?.isNone) then
      throw (missing ())
    let fs := if r.cases.isEmpty then (r.fieldsAt args).zipIdx else r.caseFields args 0
    let overrides := r.emptyValue?.getD []
    let values := Std.HashMap.ofList overrides
    let fields := fs.map fun (f,i) => (PlaceStep.field ty i, f.ty, values[f.name]?)
    unless values.size == overrides.length && (fields.filter (·.2.2.isSome)).length == overrides.length do
      throw (missing ())
    for (_,t,n) in fields do
      if let some v := n then
        unless t.intDomain?.any (·.contains v) do throw (missing ())
    return fields
  | _ => throw (missing ())

/-- Validate the inline types only. A vacant buffer or sparse bank has
    no live elements. Only nonzero overrides need individual writes. -/
def emptyWrites (records : List Record) (ty : Ty) : Result EmptyWrites := do
  let (types,cycle) ← Analysis.Postorder.ofRoots [ty] fun t => do
    return (← emptyFields records t).filterMap fun (_,e,n) => if n.isNone then some e else none
  if cycle then throw "recursive inline region edit resident"
  let mut plans : Std.HashMap Ty EmptyWrites := {}
  for t in types do
    let mut writes := #[]
    for (step,e,n) in ← emptyFields records t do
      match n with
      | some v => if v != 0 then writes := writes.push ([step],v)
      | none =>
        for (path,v) in plans[e]! do writes := writes.push (step :: path,v)
    plans := plans.insert t writes.toList
  return plans[ty]!

end Vive.Core.Foreign
