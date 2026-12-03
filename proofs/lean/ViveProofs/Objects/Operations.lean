-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Objects.Window

namespace ViveProofs.Objects


open Vive.Core Reference

namespace Window

variable (w : Window)

theorem read (view_ : readByteView s src = .ok w.view) (index : readArg s idx = .ok i.toUInt64)
    (fits : i < UInt64.size) : runOp pol s m (.object (.read dst src idx w.shape)) =
      match if i < w.n then w.get m i else none with
      | none => .ok ⟨false,s,m⟩
      | some v => .ok ⟨true,s.set! dst (some v),m⟩ := by
  simp only [runOp,objectOp,view_,index,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fits]
  unfold get n offset width storage
  by_cases valid : i < w.view.length
  · rw [if_pos valid,if_neg (Nat.not_le.mpr valid)]
    cases readObject w.shape m.regions[w.view.region]! (w.view.start+i*w.shape.layout.size) <;> rfl
  · rw [if_neg valid,if_pos (Nat.le_of_not_gt valid)]

theorem write (view_ : readByteView s dst = .ok w.view) (index : readArg s idx = .ok i.toUInt64)
    (value : liveAt s src = .ok v) (fits : i < UInt64.size) :
    runOp pol s m (.object (.write dst idx src w.shape)) =
      if i < w.n then .ok ⟨true,s,w.set m i v⟩ else .ok ⟨false,s,m⟩ := by
  simp only [runOp,objectOp,view_,index,value,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' fits]
  unfold n
  by_cases valid : i < w.view.length
  · rw [if_pos valid,if_neg (Nat.not_le.mpr valid)]; rfl
  · rw [if_neg valid,if_pos (Nat.le_of_not_gt valid)]

/-- The actual Reference write at an in-bounds index preserves the
    backing, changes only the destination element, and gives that
    exact value on the following read. The value came from a successful
    read of this shape at an arbitrary source address. -/
theorem write_read (layout : Law w.shape) (fits : w.n < UInt64.size)
    (view_ : readByteView s dst = .ok w.view) (index : readArg s idx = .ok i.toUInt64)
    (value : liveAt s src = .ok v) (loaded_ : Loaded w.shape v) (backing : w.backed m)
    (inside : i < w.n) :
    ∃ t, runOp pol s m (.object (.write dst idx src w.shape)) = .ok ⟨true,s,t⟩ ∧ w.confined m t ∧
      runOp pol s t (.object (.read out dst idx w.shape)) = .ok ⟨true,s.set! out (some v),t⟩ ∧
      ∀ j, j ≠ i → w.get t j = w.get m j := by
  have fit := Nat.lt_trans inside fits
  obtain ⟨window,after⟩ := w.stored layout backing inside loaded_
  refine ⟨_,?_,window,?_,fun j diff => by rw [after,if_neg diff]⟩
  · rw [w.write view_ index value fit,if_pos inside]
  · rw [w.read view_ index fit,if_pos inside,after,if_pos rfl]

end Window

end ViveProofs.Objects
