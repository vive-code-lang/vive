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
  exact SlotState.borrowed.inj ((checkSource_ok.mp first).symm.trans (checkSource_ok.mp second))

end ScopedRecords
end Vive.Values
