-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ResultOrder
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

open scoped Vive.Analysis.ResultOrder

def ofType (records : List Record) (t : Ty) : Result ObjectShape := do
  if t.isScalar then return .scalar t
  match t with
  | .array n elem => return .array n (← ofType records elem)
  | .named name args =>
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    unless r.reprC do throw s!"'{name}' needs repr C at an object boundary"
    return .product (r.alignment.getD 1) (← (r.fieldsAt args).mapM fun f => ofType records f.ty)
  | .var _ => return .scalar t -- resolved again after substitution
  | _ => throw s!"'{t.spelling}' has no C object representation"
partial_fixpoint

structure Layout where
  size : Nat
  alignment : Nat
  offsets : List Nat := []
  deriving Inhabited, Repr

def roundUp (n alignment : Nat) := ((n + alignment - 1) / alignment) * alignment

private def place (l field : Layout) : Layout :=
  let offset := roundUp l.size field.alignment
  { size := offset + field.size, alignment := max l.alignment field.alignment, offsets := offset :: l.offsets }

/-- The native object profile uses natural integer alignment. The C compiler
    checks this geometry against its actual declarations. -/
def layout : ObjectShape → Layout
  | .scalar t =>
    let size := match t with
      | .fp .binary32 => 4 | .fp .binary64 => 8
      | .boolean => 1
      | _ => (t.intDomain?.getD .word).rep.bits / 8
    {size, alignment := size}
  | .array count elem =>
    let item := elem.layout
    {size := count * item.size, alignment := item.alignment}
  | .product minimum fields =>
    let initial := { size := 0, alignment := minimum : Layout }
    let l := fields.attach.foldl (fun p field => place p field.val.layout) initial
    {l with size := roundUp (max 1 l.size) l.alignment, offsets := l.offsets.reverse}
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem field.property
    simp; omega

private theorem offsets (fields : List α) (getLayout : α → Layout) (initial : Layout) :
    (fields.foldl (fun l x => place l (getLayout x)) initial).offsets.length = initial.offsets.length + fields.length := by
  induction fields generalizing initial with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldl_cons, ih]
    simp only [place, List.length_cons]
    omega

theorem product_offsets (minimum : Nat) (fields : List ObjectShape) :
    (ObjectShape.product minimum fields).layout.offsets.length = fields.length := by
  rw [layout]
  simp [offsets]

end ObjectShape
end Vive.Core
