import Vive.Values.Reference.Operations

namespace Vive.Std.MapMut
open Vive.Values Vive.Values.Reference

/-- The Reference take and put used by a mutable visit restore the original
    hash and key in the same bucket with the replacement. Both steps preserve
    the allocation memory, and the put restores the original live count. -/
theorem visit_round_trip (cells : Array (Option Value)) (pos hash : UInt64)
    (within : pos.toNat < cells.size) (occupied : 0 < live)
    (present : cells[pos.toNat]? = some (some (.record [.word hash, key, old]))) :
    let gap := cells.set! pos.toNat none
    let updated := Value.record [.word hash, key, replacement]
    runOp policy #[some (.indexed live cells), none] mem (.stake 0 (.lit pos) 1) =
        .ok ⟨true, #[some (.indexed (live-1) gap), some (.record [.word hash,key,old])], mem⟩ ∧
    runOp policy #[some (.indexed (live-1) gap),some updated] mem (.sput 0 (.lit pos) 1) =
        .ok ⟨true, #[some (.indexed live (cells.set! pos.toNat (some updated))),none], mem⟩ := by
  dsimp only
  have gap : (cells.set! pos.toNat none)[pos.toNat]? = some none := by
    simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt within]
  have count : live - 1 + 1 = live := by omega
  constructor
  · simp [runOp,readIndexed,liveAt,readArg,present,bind,Except.bind,pure,Except.pure]
  · simp [runOp,readIndexed,liveAt,readArg,gap,count,bind,Except.bind,pure,Except.pure]

/-- Restoring one payload cannot change any other entry, including a later
    physical bucket that the forward iterator has yet to visit. -/
theorem other_bucket (cells : Array (Option Value)) (i j : Nat) (distinct : i ≠ j) :
    (cells.set! i replacement)[j]? = cells[j]? := by
  simp [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,distinct]

#print axioms visit_round_trip
#print axioms other_bucket
end Vive.Std.MapMut
