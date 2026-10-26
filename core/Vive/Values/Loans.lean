import Std

namespace Vive.Values

/-- A local read loan retains its immediate source until the local is dropped.
    Incoming borrowed parameters are live for the entire call. -/
inductive SlotState where
  | vacant | live | maybeWord | borrowed (origin : Nat)
  deriving DecidableEq, Inhabited

def SlotState.hasLoan (slots : Array SlotState) (origin : Nat) : Bool :=
  slots.contains (.borrowed origin)

/-- A source can have several simultaneous readers, and each reader can
    project a field, a word subspan, or another read loan. -/
inductive BorrowPath (slots : Array SlotState) : Nat → Nat → Prop
  | direct (edge : slots[child]? = some (.borrowed parent)) : BorrowPath slots parent child
  | extend (path : BorrowPath slots root parent) (edge : slots[child]? = some (.borrowed parent)) :
      BorrowPath slots root child

/-- Checking only immediate children suffices at a mutation, move or drop:
    a live descendant keeps the root protected at every nesting depth. -/
theorem BorrowPath.protects_root (path : BorrowPath slots root child) :
    SlotState.hasLoan slots root = true := by
  induction path with
  | direct edge =>
    simpa [SlotState.hasLoan] using Array.mem_of_getElem? edge
  | extend _ _ ih => exact ih

end Vive.Values
