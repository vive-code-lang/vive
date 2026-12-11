-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.Reference.Library.WordVector.Model

/-! Primitive operations on the ordered live prefix of a word buffer. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Buffer
variable {v : Buffer} {s : Slots}

def Holds (s : Slots) (i : Nat) (v : Buffer) := liveAt s i = .ok v.owner ∨ liveAt s i = .ok v.view

theorem Holds.capacity (src : Holds s i v) : readBuffer s i = .ok (v.cap,v.data) := by
  rcases src with h | h <;> rw [readBuffer,h] <;> rfl

theorem Holds.length (src : Holds s i v) : readLength s i = .ok v.len := by
  rcases src with h | h <;> rw [readLength,h] <;> change Except.ok v.data.size = _ <;> rw [data_size]

theorem Holds.borrow (src : Holds s i v) (idx : readArg s arg = .ok key) :
    runOp policy s m (.borrowCell dst i arg) =
      .ok (match v.items[key.toNat]? with
        | none => ⟨false,s,m⟩
        | some x => ⟨true,s.set! dst (some (.reference (.word x))),m⟩) := by
  rcases src with h | h <;>
    simp only [runOp,idx,h,owner,view,data,Array.getElem?_map,bind,Except.bind,pure,Except.pure] <;>
    cases v.items[key.toNat]? <;> rfl

theorem Holds.len_op (src : Holds s i v) :
    runOp policy s m (.len dst i) = .ok ⟨true,s.set! dst (some (.word v.len.toUInt64)),m⟩ := by
  rw [runOp,src.length]; rfl

theorem Holds.cap_op (src : Holds s i v) :
    runOp policy s m (.capacity dst i) = .ok ⟨true,s.set! dst (some (.word v.cap.toUInt64)),m⟩ := by
  rw [runOp,src.capacity]; rfl

end Buffer

end Vive.Core.Reference.Library.WordVector
