import Vive.Values.IR.Program
import Vive.Values.Loans

namespace Vive.Values.ChildLoans

/-- The backing and both bound operands must come from the same lowered child. -/
def window? (p : Proc) (root : Nat) (start count : Arg) : Option Nat := do
  guard (root == 0)
  let .reg first := start | none
  let .reg limit := count | none
  guard (p.childWindows.any fun w => w.first == first && w.count == limit)
  return first

/-- A bounded callee receives its backing, then one pair of bounds per
    authored child. Match the actual coordinates in the caller's frame. -/
def callWindows? (caller callee : Proc) (args : List Nat) : Option (List Nat) := do
  guard (!callee.childWindows.isEmpty && !caller.childWindows.isEmpty)
  let root ← args.head?
  (List.range callee.childWindows.length).mapM fun i => do
    let start ← args[2*i+1]?
    let count ← args[2*i+2]?
    window? caller root (.reg start) (.reg count)

private def conflicts (root : Nat) (windows : List Nat) : SlotState → Bool
  | .child owner first => owner == root && windows.contains first
  | s => s.retains root

def allows (frame : Array SlotState) (root : Nat) (windows : List Nat) : Bool :=
  !frame.any (conflicts root windows)

/-- An admitted bounded access cannot include a live reader's child. -/
theorem excludes_reader {frame : Array SlotState} {i root first : Nat} {windows : List Nat}
    (held : frame[i]? = some (.child root first))
    (granted : allows frame root windows = true) : first ∉ windows := by
  intro member
  have blocked : frame.any (conflicts root windows) = true :=
    Array.any_eq_true'.mpr ⟨_, Array.mem_of_getElem? held, by simp [conflicts, member]⟩
  simp [allows, blocked] at granted

/-- The same reader continues to deny ordinary whole-owner operations. -/
theorem protects_owner {frame : Array SlotState} {i root first : Nat}
    (held : frame[i]? = some (.child root first)) :
    SlotState.hasLoan frame root = true :=
  Array.any_eq_true'.mpr ⟨_, Array.mem_of_getElem? held, by simp [SlotState.retains]⟩

end Vive.Values.ChildLoans
