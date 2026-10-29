-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Checker
import Partitions

namespace Vive.MapVisitChecker
open Values Values.Reference Values.MapResidents.Partitions

/-- The ordinary Core scan supplies the word used to choose a cell. No
    hidden type-level brand participates in the physical index calculation. -/
theorem reference_find (cells : Array (Option Value)) (n : Nat) (start limit : UInt64) :
    let slots : Slots := #[some (.indexed n cells), some (.word start), some (.word limit), none]
    let i := IndexedBuffer.findOccupied cells start.toNat limit.toNat
    runOp policy slots m (.sfind 3 0 (.reg 1) (.reg 2)) =
      .ok ⟨true,slots.set! 3 (some (.word i.toUInt64)),m⟩ := by
  simp [runOp, readIndexed, readArg, liveAt, bind, Except.bind, pure, Except.pure]

/-- Connect both inferred edges to the original cell search. The allocation
    interpreting a hidden brand must stay pinned throughout this scope. -/
theorem checked_advance (typed : Typed c (.advance it dst) edges)
    (cursor : c.lookup it = some (.cursor brand)) (allocation : Nat → Nat)
    (s : Cursor) (cells : Array (Option Value)) (limit : UInt64) (extent : s.stop = limit.toNat) :
    let i := IndexedBuffer.findOccupied cells s.next s.stop
    if i = s.stop then edges.refusal = some c
    else edges.success = c.bind dst (.entry brand .full) ∧ i.toUInt64.toNat = i ∧
      cells[i]?.join.isSome = true ∧
      Step (allocation brand) s (.issue ⟨allocation brand,i⟩) {s with next := i+1, held := i :: s.held} := by
  obtain ⟨r,which,yes,no⟩ := advance_returns_both_outcomes typed
  have same : r = brand := by simpa [cursor] using which.symm
  subst r
  dsimp only
  split
  · exact no
  · rename_i found
    exact ⟨yes,issue_from_find s cells limit extent found⟩

end Vive.MapVisitChecker

#print axioms Vive.MapVisitChecker.reference_find
#print axioms Vive.MapVisitChecker.checked_advance
