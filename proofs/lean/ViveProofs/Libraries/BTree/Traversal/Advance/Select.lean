-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Advance.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Advance

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  (w : Layout p q) {g : Region} {s : Tape} (x : Top g s)

theorem bounds (x : Top g s) : s.used-1 < s.path.size ∧ s.used-1 < UInt64.size := by
  have := x.used
  have fits : s.path.size < UInt64.size := x.ready.fits
  have room : s.used-2+2 ≤ s.path.size := x.enough
  omega

include w

/-- Internal positions count down in either direction. -/
theorem branch (marker : x.node.child 0 ≠ 0) (u : Bank) : PC p pol q x m 19 (state x s u) := by
  let here := frameKey x.node g.r x.pos
  let next_ := frameKey x.node g.r x.following
  have active : x.cont ↔ here ≠ 0 := by
    have := x.live
    by_cases r : g.r = 0 <;> simp only [Top.cont,remains,here,frameKey,marker,r,↓reduceIte] <;> omega
  refine testZero (w.body.site 19) (frameFits x.node g.r x.live).2 rfl ?_ ?_
  · intro end_
    refine At.set (w.body.site 20) s.pop.used.toUInt64 rfl (At.jump (w.body.site 21) ?_)
    exact At.rebase (descend w x marker s.pop (x.pop fun h => active.mp h end_)) rfl
  · intro ne
    have more := active.mpr ne
    have eq : here = next_+1 := by
      by_cases r : g.r = 0 <;>
        simp only [here,next_,Top.following,next,Top.cont,remains,frameKey,marker,r,↓reduceIte] at more ⊢ <;> omega
    have sub_ : here.toUInt64 - 1 = next_.toUInt64 := by rw [eq,dec]
    refine At.bin (w.body.site 22) sub_ rfl ?_
    refine Indices.store (w.body.site 23) s.path (i:=s.used-1) (j:=next_) rfl rfl rfl (bounds x).1 (bounds x).2 ?_
    exact At.rebase (descend w x marker _ (x.keep more)) rfl

theorem leaf (marker : x.node.child 0 = 0) (u : Bank) : PC p pol q x m 7 (state x s u) := by
  let here := frameKey x.node g.r x.pos
  let stop := frameHead x.node g.r
  let next_ := frameKey x.node g.r x.following
  have active : x.cont ↔ here ≠ stop := by
    have := x.live
    by_cases r : g.r = 0 <;>
      simp only [Top.cont,remains,here,stop,frameKey,frameHead,marker,r,↓reduceIte] <;> omega
  obtain ⟨a,b⟩ := frameFits x.node g.r x.live
  refine Resident.testEq (w.body.site 7) (i:=here) (j:=stop) rfl rfl b a ?_ ?_
  · intro end_
    refine At.set (w.body.site 8) s.pop.used.toUInt64 rfl (At.jump (w.body.site 9) ?_)
    exact At.rebase (finish w x marker s.pop (x.pop fun h => active.mp h end_)) rfl
  · intro ne
    have more := active.mpr ne
    have post := x.keep more
    refine At.set (w.body.site 10) (s.used-1).toUInt64 rfl ?_
    refine At.zero (w.body.site 11) g.r rfl ?_ ?_
    · intro front
      have eq : here+1 = next_ := by
        simp only [here,next_,Top.following,next,frameKey,marker,front,↓reduceIte]
        omega
      refine At.bin (w.body.site 12) ((inc here).trans (congrArg Nat.toUInt64 eq)) rfl (At.jump (w.body.site 13) ?_)
      refine Indices.store (w.body.site 15) s.path (i:=s.used-1) (j:=next_) rfl rfl rfl
        (bounds x).1 (bounds x).2 ?_
      exact At.rebase (finish w x marker _ post) rfl
    · intro back
      have eq : here = next_+1 := by
        simp only [Top.cont,remains,back,↓reduceIte] at more
        simp only [here,next_,Top.following,next,frameKey,marker,back,↓reduceIte]
        omega
      have sub_ : here.toUInt64 - 1 = next_.toUInt64 := by rw [eq,dec]
      refine At.bin (w.body.site 14) sub_ rfl ?_
      refine Indices.store (w.body.site 15) s.path (i:=s.used-1) (j:=next_) rfl rfl rfl
        (bounds x).1 (bounds x).2 ?_
      exact At.rebase (finish w x marker _ post) rfl

end Advance

end Traversal

end ViveProofs.Libraries.BTree
