import Vive.Core.IR.Program
import Vive.Core.Loans

namespace Vive.Core

private def findRecord? (records : List Record) (name : String) : Option Record :=
  findDecl? records Record.name name

private def Record.singleRoot? (r : Record) (args : List Ty) : Option Ty := do
  return (← r.anchor).subst (r.params.zip args)

/-- A scoped record owns its data, but the exact shared view must stay live.
    Specialization resolves its root type. The anchor occupies no C field. -/
def Ty.scopeRoot? (ty : Ty) (records : List Record) : Option Ty :=
  match ty with
  | .destination e => some (.destinations e)
  | .named name args => do
    let r ← findRecord? records name
    r.singleRoot? args
  | _ => none

/-- Byte layouts affect the anchor type but grant the same permissions
    as the underlying byte descriptor. -/
def Ty.mutablePosition (ty : Ty) (records : List Record) : Bool :=
  (ty.scopeRoot? records).any (·.byteCarrier == .mutbytes)

/-- A slice or external byte-view anchor names the descriptor itself. Other
    anchors name the referent of an immutable reference. The position stores no view. -/
def Ty.anchorView (root : Ty) : Ty := match root with
  | .slice _ | .bytes | .mutbytes | .packedBytes .. => root
  | _ => .ref root

def Record.isScoped (r : Record) : Bool := r.anchor.isSome || r.pairedFields.isSome

/-- Each private position field may depend on the same immutable view as
    its container. Other fields use ordinary storage admission. -/
def Record.sameRootField (r : Record) (records : List Record) (field : Field) : Bool :=
  match r.anchor with
  | some root => r.anchorField.isNone && r.isPrivate && !r.isResource &&
    r.readableFields.isEmpty && root.byteCarrier != .mutbytes && field.ty.scopeRoot? records == some root
  | none => false

/-- Field positions in a paired record retain the roles named in its declaration,
    even if their types and the types of their views are equal. -/
def Record.pairIndices? (r : Record) : Option (Nat × Nat) := do
  let (left, right) ← r.pairedFields
  guard (left != right)
  return (← r.fields.findIdx? (·.name == left), ← r.fields.findIdx? (·.name == right))

/-- Resolve nominal roles once. Source declarations, field custody and checked
    transfers all use the same field-to-origin association. -/
def Record.productBindings (r : Record) (left right : α) : Option (List (Nat × α)) := do
  let (i,j) ← r.pairIndices?
  return [(i,left),(j,right)]

def Record.fieldOrigin? (r : Record) (field : Nat) : LoanOrigin α p → Option α
  | .exact a _ => some a
  | .product a b => (r.productBindings a b).bind (·.lookup field)
  | .alternatives .. => none

/-- Each member retains its own exact view. A slice root names the descriptor
    slot itself, as it does for a single position. -/
def Record.pairRoots? (r : Record) (records : List Record) (args : List Ty) : Option (Ty × Ty) := do
  let (left, right) ← r.pairIndices?
  let fields := r.fieldsAt args
  let a ← fields[left]!.ty.scopeRoot? records
  let b ← fields[right]!.ty.scopeRoot? records
  guard (a.byteCarrier != .mutbytes && b.byteCarrier != .mutbytes)
  return (a, b)

/-- Check the authority for every outstanding loan of an exclusive descriptor.
    Calls account for the positions handed to the callee. A position provider
    can account for the windows it explicitly lends back to its caller. -/
def ScopedRecords.coversMutableLoans (state : Array SlotState) (root : Nat) (permits : Nat → Bool) : Bool :=
  (List.range state.size).all fun i => !state[i]!.retains root || permits i

theorem ScopedRecords.covered_mutable_position {state : Array SlotState} {root i : Nat} {permits : Nat → Bool}
    (covered : coversMutableLoans state root permits = true) (valid : i < state.size)
    (held : state[i]!.retains root = true) : permits i = true := by
  unfold coversMutableLoans at covered
  have result := List.all_eq_true.mp covered i (List.mem_range.mpr valid)
  simpa [held] using result

/-- A fresh position needs sole access. An incoming position can be restored
    alongside byte results declared on its exact descriptor. Such results are
    vacant on entry and retain the descriptor at the call site. -/
def ScopedRecords.canPackMutable (state : Array SlotState) (slot : Nat → Slot) (dst root : Nat) : Bool :=
  !SlotState.hasLoan state root ||
    ((slot dst).live && coversMutableLoans state root fun i =>
      (slot i).ty.isByteView && (slot i).exactRoot? == some (slot root).name)

inductive ScopedRoots where
  | single (root : Ty)
  | pair (left right : Ty)

/-- Resolve the exact view roots of a scoped record in their declared order. -/
def Ty.scopedRoots? (ty : Ty) (records : List Record) : Option ScopedRoots := do
  if let .destination e := ty then return .single (.destinations e)
  let .named name args := ty | none
  let r ← findRecord? records name
  if let some (left, right) := r.pairRoots? records args then
    return .pair left right
  return .single (← r.singleRoot? args)

/-- Resolve a wrapper's fixed field in the type parameters of its declaration. -/
def Record.rootProjection? (r : Record) (records : List Record) : Option (Nat × Field) := do
  let field ← r.anchorField
  let .named name args ← r.anchor | none
  let root ← findRecord? records name
  guard (root.canReadFieldFrom (some r.origin) field)
  let fields := root.fieldsAt args
  let index ← fields.findIdx? (·.name == field)
  return (index, fields[index]!)

namespace ScopedRecords

/-- Only the same view slot can move or advance an already-live position. -/
def checkSource (held : SlotState) (root : Nat) : Result Unit :=
  if held = .borrowed root then .ok () else .error "scoped record belongs to a different view"

@[simp] theorem checkSource_ok : checkSource held root = .ok () ↔ held = .borrowed root := by
  unfold checkSource
  split <;> simp_all

/-- Moving the nested position preserves its exact owner slot. -/
theorem same_root_transfer (held : SlotState) (inner outer : Nat) :
    (checkSource held inner = .ok () ∧ checkSource (.borrowed inner) outer = .ok ()) ↔
      inner = outer ∧ held = .borrowed outer := by
  simp only [checkSource_ok, SlotState.loan.injEq, LoanOrigin.exact.injEq, and_true]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩

def onExit (root : Nat) (present : Bool) : SlotState :=
  if present then .borrowed root else .vacant

theorem live_protects {slots : Array SlotState} {i root : Nat} (live : slots[i]? = some (onExit root true)) :
    SlotState.hasLoan slots root = true :=
  BorrowPath.protects_root (.direct (by simpa [onExit] using live) : BorrowPath slots root i)

theorem cannot_switch {held : SlotState} (first : checkSource held a = .ok ())
    (second : checkSource held b = .ok ()) : a = b := by
  exact (LoanOrigin.exact.inj (SlotState.loan.inj ((checkSource_ok.mp first).symm.trans (checkSource_ok.mp second)))).1

def checkPair (held : SlotState) (left right : Nat) : Result Unit :=
  if held = .paired left right then .ok () else .error "paired position belongs to a different ordered pair of views"

@[simp] theorem checkPair_ok : checkPair held left right = .ok () ↔ held = .paired left right := by
  unfold checkPair
  split <;> simp_all

theorem cannot_switch_pair (a : checkPair held l r = .ok ()) (b : checkPair held x y = .ok ()) :
    l = x ∧ r = y :=
  LoanOrigin.product.inj (SlotState.loan.inj ((checkPair_ok.mp a).symm.trans (checkPair_ok.mp b)))

theorem pair_protects_both {slots : Array SlotState} {i left right : Nat}
    (held : slots[i]? = some (.paired left right)) :
    SlotState.hasLoan slots left = true ∧ SlotState.hasLoan slots right = true := by
  constructor <;> apply Array.any_eq_true'.mpr <;>
    exact ⟨_, Array.mem_of_getElem? held, by simp [SlotState.retains]⟩

/-- Packing and unpacking a nested position both require a direct projection
    of the same field from the same outer view. A shared ancestor is insufficient. -/
def checkField (held : SlotState) (root index : Nat) : Result Unit :=
  if held = .borrowed root (some index) then .ok () else .error "scoped field belongs to a different projection"

@[simp] theorem checkField_ok : checkField held root index = .ok () ↔ held = .borrowed root (some index) := by
  unfold checkField
  split <;> simp_all

theorem field_identifies_view_and_index {held : SlotState}
    (a : checkField held root index = .ok ()) (b : checkField held other field = .ok ()) :
    root = other ∧ index = field := by
  have same := LoanOrigin.exact.inj (SlotState.loan.inj ((checkField_ok.mp a).symm.trans (checkField_ok.mp b)))
  exact ⟨same.1, Option.some.inj same.2⟩

end ScopedRecords
end Vive.Core
