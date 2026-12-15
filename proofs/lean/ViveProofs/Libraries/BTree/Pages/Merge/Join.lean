-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Merge.Code

namespace ViveProofs.Libraries.BTree.Pages.Merge

open Resident.Stable (Indices)
variable {x : Site} {w v : Indices}

/-- Descendants and untouched pages are independent of the
    local rearrangement of the two rows. -/
theorem join (r : x.Room w) (j : joined x w v)
    (l : Block w x.left h a) (s : Block w x.right h b) (lh : a.count=4) (rh : b.count=4) :
    Header (full x v) x.left h (a.join (x.slot w) b).count ∧ Read (full x v) x.left h (a.join (x.slot w) b) := by
  have edit := fullEdit r j
  have size : v.size = w.size := by simpa [full] using edit.size
  have room := r.left.size
  have separate := r.left.apart r.right r.lr
  unfold Apart at separate
  have fill (i : Nat) (nonzero : x.left ≠ i) : (full x v).map i = v.map i := v.kept nonzero
  have lift (i : Nat) (miss : x.left+5 ≠ i) : (down x w).map i = w.map i := w.kept miss
  have left (i : Nat) (key : x.left < i ∧ i < x.left+5 ∨ x.left+10 ≤ i ∧ i < x.left+15) :
      (full x v).map i = w.map i := by
    rw [fill _ (by omega),Moved.kept j (by omega) (by omega),lift _ (by omega)]
  have at_ : (full x v).map (x.left+5) = x.slot w := by
    rw [fill _ (by omega),Moved.kept j (by omega) (by omega)]
    exact w.at_write (by omega) (w.sized _)
  have high : (a.join (x.slot w) b).count=9 := by simp [lh,rh]
  have hdr : Header (full x v) x.left h (a.join (x.slot w) b).count :=
    ⟨r.left.moved edit.toSame,by omega,by rw [high];exact v.at_write (by omega) (by decide),
      fun leaf => (left _ (by omega)).trans (l.hdr.marker leaf)⟩
  have low : Read (full x v) x.left h a :=
    l.read.moved (fun _ live => left _ (by omega)) (fun _ live _ => left _ (by omega))
  have right : Read (full x v) (x.left+5) h b := by
    refine s.read.moved ?_ ?_
    · intro i live
      rw [fill _ (by omega),Moved.key j (by omega) (by omega),lift _ (by omega)]
    intro i live on
    have first : x.first w ≠ 0 := s.edge on
    rw [fill _ (by omega),Moved.edge j (by rw [if_neg first];omega) (by omega),lift _ (by omega)]
  refine ⟨hdr,low.join ?_ ?_⟩
  · rw [lh];exact at_
  rw [lh];exact right

end ViveProofs.Libraries.BTree.Pages.Merge
