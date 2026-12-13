import Vive.Core.Reference.Operations

namespace Vive.Std.DequeFilter
open Vive.Core Vive.Core.Reference

/-- RingAdvance wraps at the actual capacity, including an exact reservation. -/
theorem next_slot (pos cap : UInt64) (live : pos.toNat < cap.toNat) :
    (if pos+1=cap then 0 else pos+1).toNat = (pos.toNat+1) % cap.toNat := by
  have fits := cap.toNat_lt
  have next : (pos+1).toNat = pos.toNat+1 := by
    rw [UInt64.toNat_add]; change (pos.toNat+1) % (2^64) = _
    exact Nat.mod_eq_of_lt (by omega)
  split
  · rename_i end_
    rw [←next,end_,Nat.mod_self]; rfl
  · rename_i inside
    rw [next,Nat.mod_eq_of_lt]
    have neq : (pos+1).toNat ≠ cap.toNat := fun eq => inside (UInt64.toNat_inj.mp eq)
    omega

/-- Two distinct logical offsets in one traversal never occupy the same slot.
    This applies while an unvisited resident remains beyond a compaction gap. -/
theorem separate {head cap read write : Nat} (start : head < cap) (gap : write < read) (unread : read < cap) :
    (head + write) % cap ≠ (head + read) % cap := by
  by_cases w : head + write < cap <;> by_cases r : head + read < cap
  · rw [Nat.mod_eq_of_lt w, Nat.mod_eq_of_lt r]; omega
  · rw [Nat.mod_eq_of_lt w, Nat.mod_eq_sub_mod (Nat.le_of_not_gt r),
        Nat.mod_eq_of_lt (show head + read - cap < cap by omega)]; omega
  · omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt w),
        Nat.mod_eq_of_lt (show head + write - cap < cap by omega),
        Nat.mod_eq_sub_mod (Nat.le_of_not_gt r),
        Nat.mod_eq_of_lt (show head + read - cap < cap by omega)]; omega

/-- A mutable visit transfers the original element to the caller and leaves
    the original allocation, head and unread positions available to its cursor. -/
theorem visit (cells : Array (Option Value)) (pos : UInt64)
    (present : cells[pos.toNat]? = some (some item)) :
    runOp policy #[some (.indexed count cells), none] mem (.stake 0 (.lit pos) 1) =
      .ok ⟨true, #[some (.indexed (count-1) (cells.set! pos.toNat none)), some item], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, present, bind, Except.bind, pure, Except.pure]

theorem keep (cells : Array (Option Value)) (dst : UInt64)
    (empty : cells[dst.toNat]? = some none) :
    runOp policy #[some (.indexed count cells), some item] mem (.sput 0 (.lit dst) 1) =
      .ok ⟨true, #[some (.indexed (count+1) (cells.set! dst.toNat (some item))), none], mem⟩ := by
  simp [runOp, readIndexed, liveAt, readArg, empty, bind, Except.bind, pure, Except.pure]

/-- Each close step transfers one original across the gap. The live count and
    allocation state are unchanged, and every other physical cell stays put. -/
theorem shift (cells : Array (Option Value)) (read write : UInt64)
    (empty : cells[write.toNat]? = some none) (present : cells[read.toNat]? = some (some item)) :
    let after := (cells.set! read.toNat none).set! write.toNat (some item)
    runOp policy #[some (.indexed count cells)] mem (.smove 0 (.lit read) 0 (.lit write)) =
        .ok ⟨true, #[some (.indexed count after)], mem⟩ ∧
    ∀ k, k ≠ read.toNat → k ≠ write.toNat → after[k]? = cells[k]? := by
  dsimp only
  constructor
  · simp [runOp, readIndexed, liveAt, readArg, empty, present, bind, Except.bind, pure, Except.pure]
  · intro k nr nw
    simp [Array.set!_eq_setIfInBounds, Ne.symm nr, Ne.symm nw]

#print axioms next_slot
#print axioms separate
#print axioms visit
#print axioms keep
#print axioms shift
end Vive.Std.DequeFilter
