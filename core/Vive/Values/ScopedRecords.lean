import Vive.Values.IR
import Vive.Values.Loans

namespace Vive.Values

/-- A scoped record owns its data, but the exact shared view must stay live.
    Specialization resolves its root type. The anchor occupies no C field. -/
def Ty.scopeRoot? (ty : Ty) (records : List Record) : Option Ty :=
  match ty with
  | .named name args => do
    let r ← records.find? (·.name == name)
    return (← r.anchor).subst (r.params.zip args)
  | _ => none

/-- Resolve a wrapper's fixed field in the type parameters of its declaration. -/
def Record.rootProjection? (r : Record) (records : List Record) : Option (Nat × Field) := do
  let field ← r.anchorField
  let .named name args ← r.anchor | none
  let root ← records.find? (·.name == name)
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

def onExit (root : Nat) (present : Bool) : SlotState :=
  if present then .borrowed root else .vacant

theorem live_protects {slots : Array SlotState} {i root : Nat} (live : slots[i]? = some (onExit root true)) :
    SlotState.hasLoan slots root = true :=
  BorrowPath.protects_root (.direct (by simpa [onExit] using live) : BorrowPath slots root i)

theorem cannot_switch {held : SlotState} (first : checkSource held a = .ok ())
    (second : checkSource held b = .ok ()) : a = b := by
  exact (SlotState.borrowed.inj ((checkSource_ok.mp first).symm.trans (checkSource_ok.mp second))).1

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
  have same := SlotState.borrowed.inj ((checkField_ok.mp a).symm.trans (checkField_ok.mp b))
  exact ⟨same.1, Option.some.inj same.2⟩

end ScopedRecords
end Vive.Values
