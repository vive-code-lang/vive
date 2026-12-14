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

private theorem forward (branch : x.node.child 0 ≠ 0) (zero : g.r = 0) (u : Bank) :
    PC p pol q x m 23 (state x x.addr x.pos u) := by
  have size : x.node.count < UInt64.size := Nat.lt_of_le_of_lt x.node.width (by decide)
  have after := Nat.lt_of_le_of_lt (show x.pos+1 ≤ x.node.count from x.live) size
  have goal : x.cont ↔ x.pos+1 < x.node.count := by simp [Top.cont,remains,zero]
  have pos : x.following = x.pos+1 := by simp [Top.following,next,zero]
  have ptr : x.child = x.pos+1 := by simp [Top.child,child,zero]
  refine At.bin (w.body.site 23) (inc x.pos) rfl ?_
  refine g.v.load (w.body.site 24) x.node.base x.node.header rfl rfl ?_
  refine At.lt (w.body.site 25) after size rfl rfl ?_ ?_
  · intro active
    have post := x.keep (goal.mpr active)
    simp only [frameKey,branch,↓reduceIte,pos] at post
    refine Indices.store (w.body.site 26) s.path (i:=s.used-1) (j:=x.pos+1) rfl rfl rfl
      (bounds x).1 (bounds x).2 (At.jump (w.body.site 27) (At.jump (w.body.site 29) ?_))
    refine At.rebase (descend w x branch _ post) ?_
    simp only [going,ptr]
    rfl
  · intro end_
    refine At.set (w.body.site 28) s.pop.used.toUInt64 rfl (At.jump (w.body.site 29) ?_)
    refine At.rebase (descend w x branch s.pop (x.pop fun y => end_ (goal.mp y))) ?_
    simp only [going,ptr]
    rfl

private theorem reverse_ (branch : x.node.child 0 ≠ 0) (more : g.r ≠ 0) (u : Bank) :
    PC p pol q x m 30 (state x x.addr x.pos u) := by
  have size : x.pos < UInt64.size := Nat.lt_trans x.live (Nat.lt_of_le_of_lt x.node.width (by decide))
  have goal : x.cont ↔ x.pos ≠ 0 := by simp [Top.cont,remains,more]
  have pos : x.following = x.pos-1 := by simp [Top.following,next,more]
  have ptr : x.child = x.pos := by simp [Top.child,child,more]
  refine testZero (w.body.site 30) size rfl ?_ ?_
  · intro end_
    refine At.set (w.body.site 34) s.pop.used.toUInt64 rfl ?_
    refine At.rebase (descend w x branch s.pop (x.pop fun y => goal.mp y end_)) ?_
    simp only [going,ptr]
    rfl
  · intro active
    have sub_ : x.pos.toUInt64 - 1 = (x.pos-1).toUInt64 :=
      (congrArg (fun n : Nat => n.toUInt64 - 1) (show x.pos = x.pos-1+1 by omega)).trans (dec _)
    have post := x.keep (goal.mpr active)
    simp only [frameKey,branch,↓reduceIte,pos] at post
    refine At.bin (w.body.site 31) sub_ rfl ?_
    refine Indices.store (w.body.site 32) s.path (i:=s.used-1) (j:=x.pos-1) rfl rfl rfl
      (bounds x).1 (bounds x).2 (At.jump (w.body.site 33) ?_)
    refine At.rebase (descend w x branch _ post) ?_
    simp only [going,ptr]
    rfl

theorem choose (branch : x.node.child 0 ≠ 0) (u : Bank) : PC p pol q x m 22 (state x x.addr x.pos u) :=
  At.zero (w.body.site 22) g.r rfl (fun yes => forward w x branch yes u) (fun no => reverse_ w x branch no u)

theorem leaf (marker : x.node.child 0 = 0) (u : Bank) :
    PC p pol q x m 9 (state x (frameHead x.node g.r) (frameKey x.node x.pos) u) := by
  let here := frameKey x.node x.pos
  let stop := frameHead x.node g.r
  let next_ := frameKey x.node x.following
  have active : x.cont ↔ here ≠ stop := by
    have := x.live
    by_cases r : g.r = 0 <;>
      simp only [Top.cont,remains,here,stop,frameKey,frameHead,marker,r,↓reduceIte] <;> omega
  obtain ⟨a,b⟩ := frameFits x.node g.r x.live
  refine Resident.testEq (w.body.site 9) (i:=here) (j:=stop) rfl rfl b a ?_ ?_
  · intro end_
    refine At.set (w.body.site 10) s.pop.used.toUInt64 rfl (At.jump (w.body.site 11) ?_)
    exact At.rebase (finish w x marker s.pop (x.pop fun h => active.mp h end_)) rfl
  · intro ne
    have more := active.mpr ne
    have post := x.keep more
    refine At.zero (w.body.site 12) g.r rfl ?_ ?_
    · intro front
      have eq : here+1 = next_ := by simp [here,next_,Top.following,next,frameKey,marker,front,Nat.add_assoc]
      refine At.bin (w.body.site 13) ((inc here).trans (congrArg Nat.toUInt64 eq)) rfl ?_
      refine Indices.store (w.body.site 14) s.path (i:=s.used-1) (j:=next_) rfl rfl rfl
        (bounds x).1 (bounds x).2 (At.jump (w.body.site 15) ?_)
      exact At.rebase (finish w x marker _ post) rfl
    · intro back
      have eq : here = next_+1 := by
        simp only [Top.cont,remains,back,↓reduceIte] at more
        simp only [here,next_,Top.following,next,frameKey,marker,back,↓reduceIte]
        omega
      have sub_ : here.toUInt64 - 1 = next_.toUInt64 := by rw [eq,dec]
      refine At.bin (w.body.site 16) sub_ rfl ?_
      refine Indices.store (w.body.site 17) s.path (i:=s.used-1) (j:=next_) rfl rfl rfl
        (bounds x).1 (bounds x).2 ?_
      exact At.rebase (finish w x marker _ post) rfl

end Advance

end Traversal

end ViveProofs.Libraries.BTree
