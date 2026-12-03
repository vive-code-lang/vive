-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Edit.Storage

/-! To insert into a reserved window, each exchange stores the carried
    word and picks up its successor. The resulting list is independent
    of the position reached by the exchange loop. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Buffer
variable {v : Buffer}

def push (v : Buffer) (x : UInt64) := {v with items := v.items.push x}
def insert (v : Buffer) (i : Nat) (x : UInt64) :=
  {v with items := ((v.items.toList.take i) ++ x :: (v.items.toList.drop i)).toArray}

theorem inserted (v : Buffer) (i x) :
    (v.insert i x).items.toList = v.items.toList.take i ++ x :: v.items.toList.drop i := rfl
@[simp] theorem insert_cap (v : Buffer) (i x) : (v.insert i x).cap = v.cap := rfl
@[simp] theorem insert_len (v : Buffer) (i x) : (v.insert i x).len = v.len+1 := by
  simp [len,insert]; omega
theorem Valid.insert (ok : v.Valid) (spare : v.len < v.cap) (i x) : (v.insert i x).Valid :=
  ⟨by simpa using spare,ok.fits⟩
theorem insert_end (v : Buffer) (x) : v.insert v.len x = v.push x := by
  simp [insert,len,push,←Array.length_toList,←Array.push_toList]

private theorem carry (xs : List α) (i : Nat) (hit : i < xs.length) (x : α) :
    (xs.set i x).take (i+1) ++ xs[i] :: (xs.set i x).drop (i+1) = xs.take i ++ x :: xs.drop i := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons w xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have lt : i < xs.length := by simpa using hit
      simpa using congrArg (w :: ·) (ih i lt)

theorem carried (hit : i < v.len) (x : UInt64) :
    (v.replace i x).insert (i+1) (v.get i) = v.insert i x := by
  have h : i < v.items.size := hit
  have eq := carry v.items.toList i (by simpa) x
  simp only [insert,replace,get,getElem!_pos v.items i h,Array.set!_eq_setIfInBounds,
    Array.setIfInBounds,dif_pos h,Array.toList_set]
  rw [←eq]; rfl

theorem put (src : Holds f i v) (item : liveAt f j = .ok (.word x)) (spare : v.len < v.cap) :
    runOp policy f m (.put i j) =
      .ok ⟨true,(f.set! j none).set! i (some (v.push x).owner),m⟩ := by
  simp only [runOp,src.capacity,data_size,Nat.not_le.mpr spare,↓reduceIte,item,bind,Except.bind,pure,Except.pure]
  simp [push,owner,data]
end Buffer

end Vive.Core.Reference.Library.WordVector
