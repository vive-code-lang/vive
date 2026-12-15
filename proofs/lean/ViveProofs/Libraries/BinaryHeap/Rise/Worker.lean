-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Rise.Code

namespace ViveProofs.Libraries.BinaryHeap.Rise

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

/-- Climbing after a push or a pop changes just the active prefix.
    At position zero the empty heap also returns immediately. -/
theorem worker (g : Layout p q key) (a : Ready key xs) (cap : Nat) (n : Nat) (low : n≤xs.size)
    (pos : i=0 ∨ i<n) (rise : Rising key.order (contents xs) n i) :
    Produces p pol (Machine.frame q (args cap xs i)) m (result key cap n xs m) := by
  have go : ∀ i ys, Ready key ys → n≤ys.size → (i=0 ∨ i<n) → Rising key.order (contents ys) n i →
      ∀ s, At p pol q 7 0 m (active cap ys i s) (result key cap n ys m) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro ys ready size here up s
      have fit : i<UInt64.size := by have := ready.width;omega
      refine At.lt (g.body.site 0) (i:=0) (by decide) fit rfl rfl ?_ ?_
      · intro on
        let j := parent i
        have edge : Child j i := child on
        have higher := edge.higher
        have left : j<ys.size := by omega
        have right : i<ys.size := by omega
        obtain ⟨_,c,ran,cmp⟩ := Compare.worker (cap:=cap) (pol:=pol) (m:=m) g.inner ready left right
        have minus : i.toUInt64-1=(i-1).toUInt64 := by cases i with | zero => omega | succ k => simp
        have shift_ : (i-1).toUInt64 >>> 1 = j.toUInt64 := shifted (by omega) 1 (by decide)
        refine At.write (g.body.site 1) 3 1 rfl ?_
        refine At.bin (g.body.site 2) minus rfl ?_
        refine At.bin (g.body.site 3) shift_ rfl ?_
        refine At.borrow (g.body.site 4) (.buffer cap ys) rfl ?_
        refine At.clear (g.body.site 5) 6 rfl ?_
        refine At.call g.target (g.body.site 6) (·.put 6 c) ran rfl (restore_set rfl) ?_
        refine At.clear (g.body.site 14) 5 rfl ?_
        refine At.zero (g.body.site 7) c rfl ?_ ?_
        · intro less
          let z := ys.swap i j
          have edit : Rising key.order (contents z) n j := by
            rw [Resident.Window.contents_swap right left]
            exact up.ascend edge (by omega) (cmp.three.lower less)
          have next := ih j higher z (ready.swap right left) (by simpa [z] using size) (.inr (by omega)) edit
          refine swap (g.body.site 9) ready.width right left rfl rfl rfl ?_
          refine At.set (g.body.site 10) j.toUInt64 rfl (At.jump (g.body.site 11) ?_)
          refine At.weaken (At.rebase next rfl) ?_
          rintro _ _ _ ⟨out,k,rfl,rfl,rfl,done⟩
          exact ⟨out,k,rfl,rfl,rfl,done.step (by omega) (by omega) size⟩
        intro stop
        have order := up.close (fun a parent_ => (parent_.unique edge).symm ▸ cmp.three.right stop)
        refine At.jump (g.body.site 8) ?_
        exact At.finish (g.body.site 12) (args cap ys i) rfl ⟨ys,i,rfl,rfl,rfl,.done ready order⟩
      intro stop
      have order := up.close (fun _ h => by have := h.higher;omega)
      exact At.finish (g.body.site 12) (args cap ys i) rfl ⟨ys,i,rfl,rfl,rfl,.done ready order⟩
  exact Produces.start g.body (go i xs a low pos rise Bank.empty) rfl

end ViveProofs.Libraries.BinaryHeap.Rise
