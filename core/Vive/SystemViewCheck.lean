import Vive.Memory.Check

namespace Vive.System

open Vive.Memory

def rootView (n : Nat) : Loan := ⟨⟨0, 0, n⟩, .write⟩

/-- A fork's cut fixes both child spans; errors inside those spans cannot be
repaired by allocating a larger root. -/
def requiredCells : Memory.Program → Nat
  | .skip => 0
  | .access i => i.index + 1
  | .seq p q => max (requiredCells p) (requiredCells q)
  | .fork a _ b _ => max (a.span.start + a.span.len) (b.span.start + b.span.len)

def viewStructuralOK (p : Memory.Program) := p.check (rootView (requiredCells p))

theorem view_check_iff (p : Memory.Program) (n : Nat) :
    p.check (rootView n) = true ↔ viewStructuralOK p = true ∧ requiredCells p ≤ n := by
  unfold viewStructuralOK
  induction p generalizing n with
  | skip => simp [Program.check, requiredCells]
  | access op =>
    simp [Program.check, rootView, requiredCells, Loan.allows, Loan.grants]
    omega
  | seq p q hp hq =>
    simp only [Program.check, requiredCells, Bool.and_eq_true]
    rw [hp n, hq n, hp (max (requiredCells p) (requiredCells q)), hq (max (requiredCells p) (requiredCells q))]
    simp [Nat.max_le, Nat.le_max_left, Nat.le_max_right, and_assoc, and_left_comm, and_comm]
  | fork a p b q _ _ =>
    simp [Program.check, rootView, requiredCells, Loan.reborrow, Span.within, Loan.grants,
      Nat.max_le, Nat.le_max_left, Nat.le_max_right, and_assoc, and_left_comm, and_comm]

end Vive.System
