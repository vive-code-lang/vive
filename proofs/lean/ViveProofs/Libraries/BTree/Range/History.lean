-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Order
import ViveProofs.Libraries.BTree.Range.Reader

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

/-- A single history of actual calls to the two selected endpoints. -/
inductive History (v : Arena) (p : Checked) (pol : RunPolicy) (q : Bool → CheckedProc) (m : Memory) :
    Interval → Paths → List Bool → Paths → Prop where
  | nil : History v p pol q m x s [] s
  | step (ran : Returns p pol cost (Machine.frame (q d) (Reader.args v x s none)) m (useful x)
        (Reader.args v (x.next d) t (pair v x d)) m) (side : Shift.Update s t x d)
      (next_ : History v p pol q m (x.next d) t ds out) : History v p pol q m x s (d::ds) out

theorem history (q : Bool → CheckedProc) (g : ∀ b, Reader.Layout p (q b) b) (ok : Ready v x s) (ds : List Bool) :
    ∃ out, History v p pol q m x s ds out ∧ Ready v (x.consume ds) out ∧ s.Same out := by
  induction ds generalizing x s with
  | nil => exact ⟨s,.nil,ok,.refl _⟩
  | cons d ds ih =>
    obtain ⟨_,t,ran,ready,change_⟩ := Reader.worker (pol:=pol) (m:=m) (g d) ok
    obtain ⟨out,trail,h,same⟩ := ih ready
    exact ⟨out,.step ran change_ trail,h,change_.1.trans same⟩

end Range

end ViveProofs.Libraries.BTree
