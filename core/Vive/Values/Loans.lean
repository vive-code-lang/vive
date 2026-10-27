import Std

namespace Vive.Values

/-- A local read loan retains its immediate source until the local is dropped.
    Incoming borrowed parameters are live for the entire call. -/
inductive SlotState where
  | vacant | live | maybeScalar | borrowed (origin : Nat) (field : Option Nat := none)
  deriving DecidableEq, Inhabited

def SlotState.origin? : SlotState → Option Nat
  | .borrowed origin _ => some origin
  | _ => none

def SlotState.hasLoan (slots : Array SlotState) (origin : Nat) : Bool :=
  slots.any (·.origin? == some origin)

/-- A source can have several simultaneous readers, and each reader can
    project a field, a word subspan, or another read loan. -/
inductive BorrowPath (slots : Array SlotState) : Nat → Nat → Prop
  | direct (edge : slots[child]? = some (.borrowed parent field)) : BorrowPath slots parent child
  | extend (path : BorrowPath slots root parent) (edge : slots[child]? = some (.borrowed parent field)) :
      BorrowPath slots root child

/-- Checking only immediate children suffices at a mutation, move or drop:
    a live descendant keeps the root protected at every nesting depth. -/
theorem BorrowPath.protects_root (path : BorrowPath slots root child) :
    SlotState.hasLoan slots root = true := by
  induction path with
  | direct edge =>
    exact Array.any_eq_true'.mpr ⟨_, Array.mem_of_getElem? edge, by simp [SlotState.origin?]⟩
  | extend _ _ ih => exact ih

/-- Follow at most one edge per live slot. A result borrowed from a caller
    must be derived from the input named in the procedure declaration. -/
def BorrowPath.reaches (slots : Array SlotState) (root source : Nat) : Nat → Bool
  | 0 => root == source
  | fuel + 1 =>
    if root = source then true
    else match slots[source]? with
      | some (.borrowed parent _) => reaches slots root parent fuel
      | _ => false

theorem BorrowPath.reaches_sound {slots : Array SlotState} {root source fuel : Nat}
    (h : reaches slots root source fuel = true) : root = source ∨ BorrowPath slots root source := by
  induction fuel generalizing source with
  | zero => exact Or.inl (by simpa [reaches] using h)
  | succ fuel ih =>
    by_cases same : root = source
    · exact Or.inl same
    · cases edge : slots[source]? with
      | none => simp [reaches, same, edge] at h
      | some state =>
        cases state with
        | vacant | live | maybeScalar => simp [reaches, same, edge] at h
        | borrowed parent field =>
          have prev := ih (source := parent) (by simpa [reaches, same, edge] using h)
          rcases prev with rfl | path
          · exact Or.inr (.direct edge)
          · exact Or.inr (path.extend edge)

end Vive.Values
