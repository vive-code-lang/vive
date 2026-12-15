-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Edit

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)
variable {w v u : Indices} {x : Site} {back : Bool}

structure Assignment (x : Site) (back : Bool) (w v u : Indices) : Prop where
  parent : u.map (x.point+1) = up x back w
  key : u.map (targetKey x back) = x.slot w
  link : x.first w ≠ 0 → u.map (targetEdge x back) = edge x back w
  kept : ∀ i, i ≠ x.point+1 → i ≠ targetKey x back → (x.first w = 0 ∨ i ≠ targetEdge x back) → u.map i = v.map i

theorem assign (r : x.Room w) (same : w.Same v) : Assignment x back w v (fill x back w v) := by
  have dest := extent (back:=back) r
  have away := r.root.apart dest (by cases back <;> first | exact r.pl | exact r.pr)
  unfold Apart at away
  have := bounds r
  have key : child x back < targetKey x back ∧ targetKey x back < child x back+10 := by
    cases back <;> simp [targetKey,child]
  have link : child x back+10 ≤ targetEdge x back ∧ targetEdge x back < child x back+20 := by
    cases back <;> simp [targetEdge,child]
  have := same.size
  have := r.root.size
  have := dest.size
  have putSize : (put x back w v).size=v.size := Indices.size_write
  have liftSize : (lift x back w v).size=v.size := Indices.size_write.trans putSize
  have member : up x back w < UInt64.size := by cases back <;> exact w.sized _
  have addr : edge x back w < UInt64.size := by cases back <;> exact w.sized _
  have a : (lift x back w v).map (x.point+1) = up x back w := (put x back w v).at_write (by omega) member
  have b : (lift x back w v).map (targetKey x back) = x.slot w :=
    ((put x back w v).kept (by omega)).trans (v.at_write (by omega) (w.sized _))
  have kept (i : Nat) (notP : i ≠ x.point+1) (notK : i ≠ targetKey x back) :
      (lift x back w v).map i = v.map i :=
    ((put x back w v).kept notP.symm).trans (v.kept notK.symm)
  unfold fill
  split
  · exact ⟨a,b,fun ne => by contradiction,fun i p k _ => kept i p k⟩
  let z := lift x back w v
  exact ⟨(z.kept (by omega)).trans a,(z.kept (by omega)).trans b,fun _ => z.at_write (by unfold z;omega) addr,
    fun i p k e => (z.kept (by omega)).trans (kept i p k)⟩

structure Counts (x : Site) (back : Bool) (w v u : Indices) : Prop where
  receive : u.map (child x back)=5
  lend : u.map (sibling x back)=count x back w-1
  kept : ∀ i, i ≠ x.left → i ≠ x.right → u.map i = v.map i

theorem update (r : x.Room w) (same : w.Same v) : Counts x back w v (finish x back w v) := by
  let s := v.write (sibling x back) (count x back w-1)
  have size : s.size=w.size := Indices.size_write.trans same.size
  have := same.size
  have := r.left.size
  have := r.right.size
  have bound : count x back w < UInt64.size := w.sized _
  have p : child x back < s.size := by unfold child; split <;> omega
  have q : sibling x back < v.size := by unfold sibling; split <;> omega
  have ne : child x back ≠ sibling x back := by cases back <;> first | exact r.lr | exact Ne.symm r.lr
  refine ⟨s.at_write p (by decide),(s.kept ne).trans (v.at_write q (by omega)),?_⟩
  intro i l h
  have left : child x back ≠ i := by unfold child;split <;> omega
  have right : sibling x back ≠ i := by unfold sibling;split <;> omega
  exact (s.kept left).trans (v.kept right)

end ViveProofs.Libraries.BTree.Pages.Lend
