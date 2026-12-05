-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.ResultOrder
import Vive.Core.TypeGrowth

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

abbrev Layout.array (count : Nat) (item : Layout) : Layout :=
  {size := count * item.size, alignment := item.alignment}

def Layout.product (minimum : Nat) (fields : List α) (ofField : α → Layout) : Layout :=
  let initial := { size := 0, alignment := minimum : Layout }
  let l := fields.foldl (fun p field => place p (ofField field)) initial
  {l with size := roundUp (max 1 l.size) l.alignment, offsets := l.offsets.reverse}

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
  simp [Layout.product, offsets]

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

/-- Generic element layouts are resolved again at each specialization. -/
def opening (records : List Record) (parent target : Ty) : Result Opening := do
  if let .view _ elem := target then
    if let .view _ item := parent then
      unless elem == item do throw s!"view.open requires a child of '{item.spelling}'"
    return ⟨(← ofType records elem).layout,if parent.isTypedView then .same else .fromBytes⟩
  let .view _ elem := parent | throw "opening a byte window requires a typed view source"
  let shape ← ofType records elem
  unless !TypeGrowth.isGround elem || shape.bytePlain do throw "byte projection requires unrestricted fields and no padding"
  return ⟨shape.layout,.toBytes⟩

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

theorem Ty.wholeView_iff (actual formal : Ty) : actual.wholeView formal ↔
    (actual.referent matches .named .. | .array ..) ∧
    (formal = Ty.view true actual.referent ∨ formal = Ty.view false actual.referent) := by
  cases formal <;> simp [Ty.wholeView]
  case view edit t =>
    cases edit <;> by_cases he : t = actual.referent <;> simp [he] <;> cases actual.referent <;> rfl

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
    guard (formal == .view true t || formal == .view false t ||
      (t == .octet && formal.isByteView))
    let shape ← (ObjectShape.ofType records t).toOption
    guard shape.plain
    return (.fixed n (if t.isScalar then none else some shape),t)
  | _, .slice t =>
    guard (formal == .view false t && (ObjectShape.scalar t).bytePlain)
    return (.slice,t)
  | _, .buf t =>
    guard (formal == .view true t || formal == .view false t)
    let shape ← (ObjectShape.ofType records t).toOption
    guard shape.plain
    return (.buffer shape,t)
  | _, _ => none

private theorem loanFacts (ok : Ty.elementLoan? actual formal records = some (count,elem)) :
    formal.isWindow ∧ (count.element elem).plain ∧
    match (generalizing := false) count with
    | .fixed n shape => actual.referent = .array n elem ∧
        ObjectShape.ofType records elem = .ok (shape.getD (.scalar elem)) ∧
        (formal.isExclusiveView → !actual.isLoan)
    | .slice => actual = .slice elem ∧ formal = .view false elem
    | .buffer shape => actual = .buf elem ∧ ObjectShape.ofType records elem = .ok shape
    | .place shape => actual.referent = elem ∧ ObjectShape.ofType records elem = .ok shape ∧
        actual.wholeView formal ∧ (formal.isExclusiveView → !actual.isLoan) := by
  unfold Ty.elementLoan? at ok
  by_cases chosen : actual.wholeView formal
  · simp [chosen,guard,Option.bind_eq_some] at ok
    obtain ⟨perm,shape,repr,plain,rfl,eq⟩ := ok
    subst elem
    refine ⟨?_,plain,rfl,?_,chosen,?_⟩
    · cases formal <;> first | rfl | contradiction
    · cases e : ObjectShape.ofType records actual.referent <;> simp_all [Except.toOption]
    · intro edit; simpa [edit] using perm
  simp only [if_neg chosen] at ok
  split at ok <;> simp [guard,Option.bind_eq_some] at ok
  · rename_i n t source
    obtain ⟨perm,mode,shape,repr,plain,rfl,rfl⟩ := ok
    have full : ObjectShape.ofType records t = .ok shape := by
      cases e : ObjectShape.ofType records t <;> simp_all [Except.toOption]
    have same : (if t.isScalar then none else some shape).getD (.scalar t) = shape := by
      split
      · rename_i h
        rw [ObjectShape.ofType.eq_def,if_pos h] at full
        exact Except.ok.inj full
      · rfl
    simp only [LoanExtent.element,same]
    refine ⟨?_,plain,source,full,?_⟩
    · by_cases a : formal = .view true t
      · subst formal; rfl
      by_cases b : formal = .view false t
      · subst formal; rfl
      simp [Ty.isWindow,(mode a b).2]
    · intro edit; simpa [edit] using perm
  · obtain ⟨⟨rfl,plain⟩,rfl,rfl⟩ := ok
    exact ⟨rfl,by simpa [LoanExtent.element,ObjectShape.plain] using plain,rfl,rfl⟩
  · obtain ⟨mode,shape,repr,plain,rfl,eq⟩ := ok
    rw [eq] at mode repr ⊢
    refine ⟨?_,plain,rfl,by cases e : ObjectShape.ofType records elem <;> simp_all [Except.toOption]⟩
    by_cases yes : formal = .view true elem
    · rw [yes]; rfl
    · rw [mode yes]; rfl

theorem Ty.elementLoan_spec (ok : Ty.elementLoan? actual formal records = some (count,elem)) :
    actual.referent = count.sourceType elem ∧ formal.isWindow ∧ (count.element elem).plain := by
  obtain ⟨window,plain,source⟩ := loanFacts ok
  refine ⟨?_,window,plain⟩
  cases count <;> rw [source.1] <;> rfl

theorem Ty.elementLoan_fixed (ok : Ty.elementLoan? actual formal records = some (.fixed n shape,t)) :
    actual.referent = .array n t ∧ ObjectShape.ofType records t = .ok (shape.getD (.scalar t)) :=
  ⟨(loanFacts ok).2.2.1,(loanFacts ok).2.2.2.1⟩

theorem Ty.elementLoan_slice (ok : Ty.elementLoan? actual formal records = some (.slice,t)) :
    actual = Ty.slice t := (loanFacts ok).2.2.1

theorem Ty.elementLoan_buffer (ok : Ty.elementLoan? actual formal records = some (.buffer shape,t)) :
    actual = Ty.buf t ∧ ObjectShape.ofType records t = .ok shape := (loanFacts ok).2.2

theorem Ty.elementLoan_place (ok : Ty.elementLoan? actual formal records = some (.place shape,t)) :
    actual.referent = t ∧ ObjectShape.ofType records t = .ok shape ∧
    actual.wholeView formal ∧ (formal.isExclusiveView → !actual.isLoan) := (loanFacts ok).2.2

theorem Ty.elementLoan_owned (ok : Ty.elementLoan? actual formal records = some (count,elem))
    (edit : formal.isExclusiveView) : !actual.isLoan := by
  have source := (loanFacts ok).2.2
  cases count with
  | slice => rw [source.2] at edit; contradiction
  | buffer _ => rw [source.1]; rfl
  | place _ => exact source.2.2.2 edit
  | fixed _ _ => exact source.2.2 edit

theorem Ty.elementLoan_exclusive (ok : Ty.elementLoan? actual formal records = some (count,elem))
    (edit : formal.isExclusiveView) : actual = count.sourceType elem ∧ count ≠ .slice := by
  have owned := Ty.elementLoan_owned ok edit
  have src := (Ty.elementLoan_spec ok).1
  constructor
  · cases actual <;> first | exact src | contradiction
  · intro eq
    subst count
    rw [Ty.elementLoan_slice ok] at owned
    contradiction

end Vive.Core
