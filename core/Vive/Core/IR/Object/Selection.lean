-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object
import Vive.Core.IR.FieldLookup

/-! Resolve named paths into byte windows or typed views. The instruction
    representation needs only the resulting projection descriptor. -/
namespace Vive.Core.ObjectShape

def selectWindow (records : List Record) (outer : Ty) (target : Option Ty) (path : List String) : Result Projection := do
  let parent ← ofType records outer
  let mut ty := outer
  let mut shape := parent
  let mut offset := 0
  for field in path do
    let .named name args := ty | throw s!"'{ty.spelling}' has no field '{field}'"
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    let some (i,child) := r.fieldType? args field | throw s!"'{name}' has no field '{field}'"
    let .product _ items := shape | throw "expected a C record"
    offset := offset + shape.layout.offsets[i]!
    shape := items[i]!
    ty := child
  let elem := target.getD .octet
  let count ← if target.isNone then do
    unless shape.bytePlain do throw "byte projection requires unrestricted fields and no padding"
    pure shape.layout.size
  else if ty == elem then pure 1 else do
    let .array n t := ty | throw s!"expected a view of '{ty.spelling}'"
    unless t == elem do throw s!"expected a view of '{t.spelling}'"
    pure n
  let layout := (← ofType records elem).layout
  unless offset + count * layout.size ≤ parent.layout.size do throw "projection exceeds its record"
  return ⟨path, parent, offset, count, layout⟩

def projection (records : List Record) (outer elem : Ty) (path : List String) : Result Projection :=
  selectWindow records outer (some elem) path

end Vive.Core.ObjectShape
