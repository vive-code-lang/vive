import Vive.Core.IndexedBuffer
import Vive.Core.Reference.Operations

namespace Vive.Std.HashStorage
open Vive.Core Vive.Core.Reference

/-- The entry capacity exposed to a map client is the same strict bound used
    before insertion. A new distinct key fits up to and including that count. -/
theorem map_room (buckets live : Nat) :
    live < buckets - buckets/4 ↔ live+1 ≤ buckets - buckets/4 := by omega

/-- Below the set's dense capacity, at least one of its two insertion paths is
    available: reuse a free slot below top, or extend the dense high-water mark. -/
theorem set_room (inside : top ≤ cap) (partition : live + free = top) :
    live < cap ↔ 0 < free ∨ top < cap := by omega

/-- The bucket-head clear touches only the allocated directory. The subsequent
    per-slot links start exactly at dirs; a fresh insertion can overwrite any
    such link without going outside the retained metadata owner. -/
theorem metadata_room (capacity : Nat) (i : Nat) (live : i < capacity) :
    i < 2*capacity ∧ 2*capacity+i < 3*capacity := by omega

theorem first_resident (cells : Array (Option α)) (present : cells[j]?.join.isSome = true)
    (live : j < cells.size) (afterStart : start ≤ j) :
    let pos := IndexedBuffer.findOccupied cells start cells.size
    start ≤ pos ∧ pos < cells.size ∧ cells[pos]?.join.isSome ∧
      ∀ k, start ≤ k → k < pos → cells[k]?.join.isSome = false := by
  obtain ⟨either, gap⟩ := IndexedBuffer.findOccupied_spec cells start cells.size
  rcases either with done | found
  · have none := gap j afterStart (by simpa [done] using live)
    rw [present] at none
    contradiction
  · obtain ⟨lo, hi, used⟩ := found
    refine ⟨lo, by simpa using hi, used, ?_⟩
    intro k hk beyond
    exact gap k hk (by omega)

/-- Taking a visited bucket transfers the original value into the output.
    The sparse backing keeps its capacity and the allocator memory is untouched. -/
theorem take_resident (cells : Array (Option Value)) (pos : UInt64) (item : Value)
    (resident : cells[pos.toNat]? = some (some item)) :
    runOp policy #[some (.indexed count cells), none] mem (.stake 0 (.lit pos) 1) =
      .ok ⟨true, #[some (.indexed (count-1) (cells.set! pos.toNat none)), some item], mem⟩ ∧
      (cells.set! pos.toNat none).size = cells.size := by
  constructor
  · simp [runOp, readIndexed, liveAt, readArg, resident, bind, Except.bind, pure, Except.pure]
  · simp

#print axioms map_room
#print axioms set_room
#print axioms metadata_room
#print axioms first_resident
#print axioms take_resident
end Vive.Std.HashStorage
