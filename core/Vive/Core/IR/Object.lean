-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ResultOrder
import Vive.Core.IR.Record

namespace Vive.Core

/-- Representation of an inline value that can cross a C object boundary.
    Descriptors, loans and opaque resources are never byte data. -/
inductive ObjectShape where
  | scalar (ty : Ty)
  | array (count : Nat) (element : ObjectShape)
  | product (alignment : Nat) (fields : List ObjectShape)
  deriving Repr, Inhabited

/-- A C product uses its declared fields in sequence. Opaque handles
    and tagged payloads have their own representations. -/
def Record.isCProduct (r : Record) := r.reprC && !r.isHostOwned && r.cases.isEmpty

namespace ObjectShape

open scoped Vive.Analysis.ResultOrder

def productError (name : String) (reprC : Bool) :=
  if reprC then s!"'{name}': repr C requires a public ordinary product"
  else s!"'{name}' needs repr C at an object boundary"

def ofType (records : List Record) (t : Ty) : Result ObjectShape := do
  if t.isScalar then return .scalar t
  match t with
  | .array n elem => return .array n (← ofType records elem)
  | .named name args =>
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    unless r.isCProduct do throw (productError name r.reprC)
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

def Layout.place (l field : Layout) : Layout :=
  let offset := roundUp l.size field.alignment
  { size := offset + field.size, alignment := max l.alignment field.alignment, offsets := offset :: l.offsets }

abbrev Layout.array (count : Nat) (item : Layout) : Layout :=
  {size := count * item.size, alignment := item.alignment}

def Layout.finish (l : Layout) : Layout :=
  {l with size := roundUp (max 1 l.size) l.alignment, offsets := l.offsets.reverse}

def Layout.product (minimum : Nat) (fields : List α) (ofField : α → Layout) : Layout :=
  let initial := { size := 0, alignment := minimum : Layout }
  (fields.foldl (fun p field => p.place (ofField field)) initial).finish

/-- The native object profile uses natural integer alignment. The C compiler
    checks this geometry against its actual declarations. -/
def layout : ObjectShape → Layout
  | .scalar t =>
    let size := match t with
      | .fp .binary32 => 4 | .fp .binary64 => 8
      | .boolean => 1
      | _ => (t.intDomain?.getD .word).rep.bits / 8
    {size, alignment := size}
  | .array count elem => Layout.array count elem.layout
  | .product minimum fields => Layout.product minimum fields.attach fun field => field.val.layout
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem field.property
    simp; omega

/-- At least one side of an opening is typed. Its layout supplies the
    element width while the mode fixes the units on each side. -/
inductive OpenMode where
  | fromBytes | same | toBytes
  deriving BEq, DecidableEq, Repr, Inhabited

structure Opening where
  layout : Layout
  mode : OpenMode
  deriving Repr, Inhabited

def Opening.byElement (opening : Opening) : Bool := opening.mode != .fromBytes

def Opening.parentStride (opening : Opening) : Nat :=
  if opening.byElement then opening.layout.size else 1

def Opening.childStride (opening : Opening) : Nat :=
  if opening.mode == .toBytes then 1 else opening.layout.size

/-- A typed view over one inline member or the elements of its fixed array. -/
structure Projection where
  path : List String
  parent : ObjectShape
  offset : Nat
  count : Nat
  layout : Layout
  deriving Repr, Inhabited

/-- Byte loans expose every bit of the selected object. -/
def bytePlain : ObjectShape → Bool
  | .scalar .word | .scalar .octet | .scalar (.fp _) => true
  | .scalar (.integer d) => d.storage.unrestricted
  | .scalar _ => false
  | .array _ elem => elem.bytePlain
  | shape@(.product _ fields) => fields.attach.all (fun f => f.val.bytePlain) &&
      (fields.map (·.layout.size)).sum == shape.layout.size
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

/-- Typed access preserves padding and requires unrestricted scalar leaves. -/
def plain : ObjectShape → Bool
  | .scalar t => (ObjectShape.scalar t).bytePlain
  | .array _ elem => elem.plain
  | .product _ fields => fields.attach.all (fun f => f.val.plain)
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

end ObjectShape

/-- A native view counts elements. Inline storage has a statically known
    extent, while a slice describes the part selected by the caller. -/
inductive LoanExtent where
  | fixed (count : Nat) (shape : Option ObjectShape)
  | slice
  | buffer (shape : ObjectShape)
  | place (shape : ObjectShape)
  deriving Repr, Inhabited

def LoanExtent.sourceType (extent : LoanExtent) (t : Ty) : Ty :=
  match extent with
  | .fixed n _ => .array n t
  | .slice => .slice t
  | .buffer _ => .buf t
  | .place _ => t

def LoanExtent.element (extent : LoanExtent) (t : Ty) : ObjectShape :=
  match extent with
  | .fixed _ shape => shape.getD (.scalar t)
  | .buffer shape | .place shape => shape
  | .slice => .scalar t

/-- The formal selects one complete inline object by its exact type. -/
def Ty.wholeView (actual formal : Ty) : Bool :=
  match formal with
  | .view _ t => (t matches .named .. | .array ..) && t == actual.referent
  | _ => false

/-- Byte descriptors store octets. Packed decoding happens in the view. -/
def Ty.viewsElement (formal elem : Ty) : Bool :=
  match formal with
  | .view _ t => t == elem
  | _ => elem == .octet && formal.isByteView

/-- Only unrestricted elements can cross from typed storage to a native layout.
    Slices and references lend shared access. Directly held places and buffers can lend edits. -/
def Ty.elementLoan? (actual formal : Ty) (records : List Record) : Option (LoanExtent × Ty) := do
  if actual.wholeView formal then
    guard (!actual.isLoan || !formal.isExclusiveView)
    let shape ← (ObjectShape.ofType records actual.referent).toOption
    guard shape.plain
    return (.place shape,actual.referent)
  match actual.referent, actual with
  | .array n t, _ =>
    guard (!actual.isLoan || !formal.isExclusiveView)
    guard (formal.viewsElement t)
    let shape ← (ObjectShape.ofType records t).toOption
    guard shape.plain
    return (.fixed n (if t.isScalar then none else some shape),t)
  | _, .slice t =>
    guard (formal == .view false t && (ObjectShape.scalar t).bytePlain)
    return (.slice,t)
  | _, .buf t =>
    guard (formal.viewsElement t)
    let shape ← (ObjectShape.ofType records t).toOption
    guard shape.plain
    return (.buffer shape,t)
  | _, _ => none

end Vive.Core
