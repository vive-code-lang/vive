-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.Core

/-- Representation of an inline value that can cross a C object boundary.
    Descriptors, loans and opaque resources are never byte data. -/
inductive ObjectShape where
  | scalar (ty : Ty)
  | array (count : Nat) (element : ObjectShape)
  | product (alignment : Nat) (fields : List ObjectShape)
  deriving Repr, Inhabited

namespace ObjectShape

partial def ofType (records : List Record) (t : Ty) : Result ObjectShape := do
  if t.isScalar then return .scalar t
  match t with
  | .array n elem => return .array n (← ofType records elem)
  | .named name args =>
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    unless r.reprC do throw s!"'{name}' needs repr C at an object boundary"
    return .product (r.alignment.getD 1) (← (r.fieldsAt args).mapM fun f => ofType records f.ty)
  | .var _ => return .scalar t -- resolved again after substitution
  | _ => throw s!"'{t.spelling}' has no C object representation"

structure Layout where
  size : Nat
  alignment : Nat
  offsets : List Nat := []
  deriving Inhabited, Repr

def roundUp (n alignment : Nat) := ((n + alignment - 1) / alignment) * alignment

/-- The native object profile uses natural integer alignment. The C compiler
    checks this geometry against its actual declarations. -/
partial def layout : ObjectShape → Layout
  | .scalar t =>
    let size := match t with
      | .fp .binary32 => 4 | .fp .binary64 => 8
      | .boolean => 1
      | _ => (t.intDomain?.getD .word).rep.bits / 8
    {size, alignment := size}
  | .array count elem =>
    let item := elem.layout
    {size := count * item.size, alignment := item.alignment}
  | .product minimum fields => Id.run do
    let mut alignment := minimum
    let mut size := 0
    let mut offsets := []
    for field in fields do
      let member := field.layout
      alignment := max alignment member.alignment
      let offset := roundUp size member.alignment
      offsets := offset :: offsets
      size := offset + member.size
    return {size := roundUp (max 1 size) alignment, alignment, offsets := offsets.reverse}

end ObjectShape
end Vive.Core
