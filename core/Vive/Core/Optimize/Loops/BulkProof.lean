-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Optimize.Loops.Proof

namespace Vive.Core.Loops.Ordered.Bulk
open Reference

/-- A successful put consumes one free cell. A full buffer exposes the
    preceding writes and refuses the next element. -/
def put (cap : Nat) (cells : Array α) (x : α) : Turn (Array α) :=
  if cells.size < cap then .again (cells.push x) else .leave cells

theorem referencePut (root : liveAt slots buf = .ok (.buffer cap cells))
    (item : liveAt slots elem = .ok value) :
    runOp policy slots mem (.put buf elem) = match put cap cells value with
      | .again next => .ok ⟨true, (slots.set! elem none).set! buf (some (.buffer cap next)), mem⟩
      | .leave _ => .ok ⟨false, slots, mem⟩ := by
  rw [Reference.put_at root item]
  by_cases fits : cells.size < cap <;> simp [put, fits]

/-- A fitted sequence appends every resident in order. Its scalar fallback
    retains exactly the writes preceding the first capacity refusal. -/
theorem puts (initial : cells.size ≤ cap) (items : List α) :
    Batch.run (put cap) items cells =
      if items.length ≤ cap - cells.size then .again (cells ++ items.toArray)
      else .leave (cells ++ (items.take (cap - cells.size)).toArray) := by
  induction items generalizing cells with
  | nil => simp [Batch.run]
  | cons x xs ih =>
    by_cases room : cells.size < cap
    · have rest : (cells.push x).size ≤ cap := by simp; omega
      have advance : cap - cells.size = (cap - (cells.push x).size) + 1 := by simp; omega
      simp only [Batch.run, put, if_pos room]
      rw [ih rest, advance]
      have extend (tail : Array α) : cells.push x ++ tail = cells ++ (#[x] ++ tail) := by
        rw [Array.push_eq_append_singleton, Array.append_assoc]
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      by_cases fit : xs.length ≤ cap - (cells.push x).size
      · rw [if_pos fit, if_pos fit, List.toArray_cons, extend]
      · rw [if_neg fit, if_neg fit, List.take_succ_cons, List.toArray_cons, extend]
    · have exhausted : cap - cells.size = 0 := by omega
      simp [Batch.run, put, room, exhausted]

/-- A checked slice append that fits and its completed scalar puts publish the
    same resident sequence and allocator state. -/
theorem referenceAppend (root : liveAt slots buf = .ok (.buffer cap live))
    (view : liveAt slots src = .ok (.slice cells lo hi))
    (fits : live.size + (cells.toSubarray lo hi).size ≤ cap)
    (completed : Batch.run (put cap) (IndexedBuffer.materialize (cells.toSubarray lo hi)).toList live = .again next) :
    runOp policy slots mem (.appendSlice buf src) =
      .ok ⟨true, slots.set! buf (some (.buffer cap next)), mem⟩ := by
  rw [puts (by omega)] at completed
  split at completed
  · cases completed
    rw [Reference.appendSlice_at root view, if_pos fits]
  · contradiction

end Vive.Core.Loops.Ordered.Bulk
