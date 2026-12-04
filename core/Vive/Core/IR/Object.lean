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

/-- A C product uses its declared fields in sequence. Opaque handles
    and tagged payloads have their own representations. -/
def Record.isCProduct (r : Record) := r.reprC && !r.isHostOwned && r.cases.isEmpty

namespace ObjectShape

open scoped Vive.Analysis.ResultOrder

def ofType (records : List Record) (t : Ty) : Result ObjectShape := do
  if t.isScalar then return .scalar t
  match t with
  | .array n elem => return .array n (← ofType records elem)
  | .named name args =>
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    unless r.isCProduct do
      throw (if r.reprC then s!"'{name}': repr C requires a public ordinary product" else s!"'{name}' needs repr C at an object boundary")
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

/-- Opening a view counts the offset in parent elements. A byte parent
    has stride one. A typed parent has the same element as the child. -/
structure Opening where
  layout : Layout
  byElement : Bool
  deriving Repr, Inhabited

def Opening.parentStride (opening : Opening) : Nat :=
  if opening.byElement then opening.layout.size else 1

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
  | .scalar (.integer d) => d.unrestricted
  | .scalar _ => false
  | .array _ elem => elem.bytePlain
  | shape@(.product _ fields) => fields.attach.all (fun f => f.val.bytePlain) &&
      (fields.map (·.layout.size)).sum == shape.layout.size
termination_by shape => sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

def selectWindow (records : List Record) (outer : Ty) (target : Option Ty) (path : List String) : Result Projection := do
  let parent ← ofType records outer
  let mut ty := outer
  let mut shape := parent
  let mut offset := 0
  for field in path do
    let .named name args := ty | throw s!"'{ty.spelling}' has no field '{field}'"
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    let fields := r.fieldsAt args
    let some i := fields.findIdx? (·.name == field) | throw s!"'{name}' has no field '{field}'"
    let .product _ items := shape | throw "expected a C record"
    offset := offset + shape.layout.offsets[i]!
    shape := items[i]!
    ty := fields[i]!.ty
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

end ObjectShape

/-- A native view counts elements. Inline storage has a statically known
    extent, while a slice describes the part selected by the caller. -/
inductive LoanExtent where
  | fixed (count : Nat)
  | slice
  deriving BEq, DecidableEq, Repr, Inhabited

def LoanExtent.sourceType (extent : LoanExtent) (t : Ty) : Ty :=
  match extent with | .fixed n => .array n t | .slice => .slice t

/-- Only unrestricted elements can cross from typed storage to a native layout.
    A slice or array reference lends shared access. Only the array can lend edits. -/
def Ty.elementLoan? (actual formal : Ty) : Option (LoanExtent × Ty) := do
  let .array n elem := actual.referent |
    let .slice t := actual | none
    guard (formal == .view false t && (ObjectShape.scalar t).bytePlain)
    return (.slice,t)
  guard (!actual.isLoan || !formal.isExclusiveView)
  guard (ObjectShape.scalar elem).bytePlain
  guard (formal == .view true elem || formal == .view false elem ||
    (elem == .octet && formal.isByteView))
  return (.fixed n,elem)

theorem Ty.elementLoan_spec {actual formal : Ty} (ok : actual.elementLoan? formal = some (count,elem)) :
    actual.referent = count.sourceType elem ∧ formal.isWindow ∧ (ObjectShape.scalar elem).bytePlain := by
  unfold Ty.elementLoan? at ok
  split at ok
  · simp [guard,Option.bind_eq_some] at ok
    rename_i cardinal type eq
    obtain ⟨_,plain,allowed,n,e⟩ := ok
    subst count; subst elem
    refine ⟨eq,?_,plain⟩
    by_cases a : formal = .view true type
    · subst formal; rfl
    by_cases b : formal = .view false type
    · subst formal; rfl
    simp [Ty.isWindow,(allowed a b).2]
  · split at ok <;> try contradiction
    simp [guard,Option.bind_eq_some] at ok
    obtain ⟨⟨rfl,plain⟩,rfl,rfl⟩ := ok
    exact ⟨rfl,rfl,plain⟩

theorem Ty.elementLoan_slice {actual formal : Ty} (h : actual.elementLoan? formal = some (.slice,t)) :
    actual = Ty.slice t := by
  unfold Ty.elementLoan? at h
  split at h
  · simp [guard,Option.bind_eq_some] at h
  · split at h <;> try contradiction
    simp [guard,Option.bind_eq_some] at h
    obtain ⟨_,rfl⟩ := h
    rfl

theorem Ty.elementLoan_exclusive {actual formal : Ty} (ok : actual.elementLoan? formal = some (count,elem))
    (edit : formal.isExclusiveView) : ∃ n, count = .fixed n ∧ actual = Ty.array n elem := by
  cases count with
  | slice =>
    rw [Ty.elementLoan_slice ok] at ok
    simp [Ty.elementLoan?, Ty.referent,guard,Option.bind_eq_some] at ok
    rw [ok.1] at edit
    contradiction
  | fixed n =>
    refine ⟨n,rfl,?_⟩
    have shape := (Ty.elementLoan_spec ok).1
    change actual.referent = Ty.array n elem at shape
    cases actual <;> try exact shape
    simp [Ty.elementLoan?,shape,Ty.isLoan,edit,guard,Option.bind_eq_some] at ok

end Vive.Core
