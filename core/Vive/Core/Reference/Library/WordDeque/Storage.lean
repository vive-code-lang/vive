-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.Reference.Library.WordDeque.Model

/-! The sparse storage primitives report the logical count and
    capacity separately. A borrow reads precisely the occupied
    physical slot selected by the circular position. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Image
variable {s : Image α} {f : Slots}

def Holds (f : Slots) (i : Nat) (s : Image α) :=
  liveAt f i = .ok s.storage ∨ liveAt f i = .ok (.reference s.storage)

theorem Holds.indexed (h : Holds f i s) : readIndexed f i = .ok (s.count,s.cells) := by
  rcases h with src | src <;> rw [readIndexed,src] <;> rfl

theorem Holds.length (h : Holds f i s) :
    runOp policy f m (.slen j i) = .ok ⟨true,f.set! j (some (.word s.count.toUInt64)),m⟩ := by
  rw [runOp,h.indexed]; rfl

theorem Holds.capacity (h : Holds f i s) :
    runOp policy f m (.scap j i) = .ok ⟨true,f.set! j (some (.word s.cap.toUInt64)),m⟩ := by
  simp only [runOp,h.indexed,size,bind,Except.bind,pure,Except.pure]

theorem Holds.borrow (h : Holds f i s) (idx : readArg f a = .ok n)
    (item : s.cells[n.toNat]? = some (some x)) :
    runOp policy f m (.borrowCell j i a) = .ok ⟨true,f.set! j (some (.reference x)),m⟩ := by
  rcases h with src | src <;> simp [runOp,src,storage,idx,item,bind,Except.bind,pure,Except.pure]
end Image

theorem Ring.Valid.borrow {v : Ring α} (valid : v.Valid) (lt : i < v.len)
    (s : Image.Holds f src v.image) (arg : readArg f a = .ok (v.pos i).toUInt64) :
    runOp policy f m (.borrowCell j src a) = .ok ⟨true,f.set! j (some (.reference (Resident.value (v.get i)))),m⟩ := by
  apply s.borrow arg
  have pos := valid.position (Nat.lt_of_lt_of_le lt valid.bound)
  rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans pos valid.word)]
  exact valid.backing lt

end Vive.Core.Reference.Library.WordDeque
