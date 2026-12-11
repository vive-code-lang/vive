-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BufferRepeat.State

/-! The only request occurs at buffer initialization. Seeding,
    measuring and extending the prefix preserve its resulting memory. -/
namespace Vive.Core.Reference.Library.BufferRepeat
variable {n : UInt64} {v : Value} {k : Nat} {r : Registers} {m : Memory} {policy : RunPolicy}

theorem allocate (req : Reference.request policy m n.toNat = (ok,after)) :
    runOp policy (begin_ dst n v) m (.init 0 (.reg 1)) =
      .ok ⟨ok,if ok then active n v 0 {} else begin_ dst n v,after⟩ := by
  have qty : readArg (begin_ dst n v) (.reg 1) = .ok n := rfl
  simp only [runOp,qty,req,bind,Except.bind,pure,Except.pure]
  cases ok <;> rfl

theorem zero : runOp policy (active n v 0 {}) m (.cmp .eq (.reg 1) (.lit 0)) =
    .ok ⟨n == 0,active n v 0 {},m⟩ := rfl

def Seed (wordCopy : Bool) (v : Value) := wordCopy = true → ∃ w, v = .word w

theorem seed (fit : Seed wordCopy v) :
    runOp policy (active n v 0 {}) m (seedOp wordCopy) = .ok ⟨true,seeded n v,m⟩ := by
  cases wordCopy
  · rfl
  · obtain ⟨_,rfl⟩ := fit rfl
    rfl

theorem place (positive : 0 < n.toNat) :
    runOp policy (seeded n v) m (.put 0 3) = .ok ⟨true,active n v 1 {},m⟩ := by
  have get : readBuffer (seeded n v) 0 = .ok (n.toNat,#[]) := rfl
  have val : liveAt (seeded n v) 3 = .ok v := rfl
  simp only [runOp,get,val,Array.size_empty,Nat.not_le.mpr positive,↓reduceIte,bind,Except.bind,pure,Except.pure]
  rfl

theorem measure : runOp policy (active n v k r) m (.len 4 0) = .ok ⟨true,active n v k (measured k r),m⟩ := by
  have len : readLength (active n v k r) 0 = .ok (Array.replicate k v).size := rfl
  simp only [runOp,len,Array.size_replicate,bind,Except.bind,pure,Except.pure]
  rfl

theorem compare (le : k ≤ n.toNat) :
    runOp policy (active n v k (measured k r)) m (.cmp .lt (.reg 4) (.reg 1)) =
      .ok ⟨decide (k < n.toNat),active n v k (measured k r),m⟩ := by
  have eq : decide (k.toUInt64 < n) = decide (k < n.toNat) := by simp only [UInt64.lt_iff_toNat_lt,cast le]
  rw [←eq]
  rfl

theorem distance : runOp policy (active n v k (measured k r)) m (.bin .sub 5 (.reg 1) (.reg 4)) =
    .ok ⟨true,active n v k (ready n k r),m⟩ := rfl

theorem limit : runOp policy (active n v k (ready n k r)) m (.select .lt 6 (.reg 5) (.reg 4) (.reg 5) (.reg 4)) =
    .ok ⟨true,active n v k (prepared n k),m⟩ := by
  have left : readArg (active n v k (ready n k r)) (.reg 5) = .ok (room n k) := rfl
  have right : readArg (active n v k (ready n k r)) (.reg 4) = .ok k.toUInt64 := rfl
  by_cases h : room n k < k.toUInt64 <;> simp [runOp,left,right,IR.Cmp.eval,prepared,width,h,bind,Except.bind,pure,Except.pure] <;> rfl

theorem restore (le : k ≤ n.toNat) :
    runOp policy (active n v k (prepared n k)) m (.extendWithin 0 (.lit 0) (.reg 6)) =
      .ok ⟨true,active n v (grown n.toNat k) (prepared n k),m⟩ := by
  let s := active n v k (prepared n k)
  have current : readBuffer s 0 = .ok (n.toNat,Array.replicate k v) := rfl
  have start : readArg s (.lit 0) = .ok 0 := rfl
  have stop : readArg s (.reg 6) = .ok (width n k) := rfl
  change runOp policy s _ _ = _
  simp only [runOp,current,start,stop,width_eq le,UInt64.toNat_zero,replicates v le,bind,Except.bind,pure,Except.pure]
  rfl

end Vive.Core.Reference.Library.BufferRepeat
