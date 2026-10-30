import Vive.Values.IndexedBuffer
import Vive.Values.Reference.Operations

namespace Vive.Std.DequeContiguous
open Vive.Values Vive.Values.Reference

/-- Failure leaves the whole frame intact. On success only this table's
    layout changes; the live count and all allocator state stay the same. -/
theorem rotate_frame (frame : Slots) (table : Nat) (cells : Array (Option Value))
    (root : readIndexed frame table = .ok (count,cells))
    (a : readArg frame first = .ok lo) (b : readArg frame cut = .ok mid)
    (c : readArg frame stop = .ok hi) :
    runOp policy frame memory (.srotate table first cut stop) =
      match IndexedBuffer.rotateOccupied cells lo.toNat mid.toNat hi.toNat with
      | none => .ok ⟨false, frame, memory⟩
      | some rotated => .ok ⟨true, frame.set! table (some (.indexed count rotated)), memory⟩ := by
  simp only [runOp, root, a, b, c, bind, Except.bind, pure, Except.pure]
  cases rotated : IndexedBuffer.rotateOccupied cells lo.toNat mid.toNat hi.toNat <;> rfl

#print axioms rotate_frame
#print axioms IndexedBuffer.rotateOccupied_perm
end Vive.Std.DequeContiguous
