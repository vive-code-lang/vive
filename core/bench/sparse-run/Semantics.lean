import Vive.Values.IndexedBuffer
import Vive.Values.Reference.Operations

namespace Vive.Std.SparseRun
open Vive.Values Vive.Values.Reference

/-- On success precisely one indexed store changes, its occupancy stays constant,
    and its cells are a permutation. Refusal retains the original frame and both
    exits preserve the entire allocator state. -/
theorem move_frame (frame : Slots) (table : Nat) (cells : Array (Option Value))
    (root : readIndexed frame table = .ok (count,cells))
    (a : readArg frame first = .ok beginAt) (b : readArg frame stop = .ok endAt)
    (c : readArg frame dest = .ok writeAt) :
    runOp policy frame memory (.smoveWithin table first stop dest) =
      match IndexedBuffer.moveWithin cells beginAt.toNat endAt.toNat writeAt.toNat with
      | none => .ok ⟨false, frame, memory⟩
      | some moved => .ok ⟨true, frame.set! table (some (.indexed count moved)), memory⟩ := by
  simp only [runOp, root, a, b, c, bind, Except.bind, pure, Except.pure]
  cases change : IndexedBuffer.moveWithin cells beginAt.toNat endAt.toNat writeAt.toNat <;> rfl

#print axioms move_frame
#print axioms IndexedBuffer.moveWithin_perm
end Vive.Std.SparseRun
