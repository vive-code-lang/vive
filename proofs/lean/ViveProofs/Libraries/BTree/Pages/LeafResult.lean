-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.EraseLeaf
import ViveProofs.Libraries.BTree.Pages.Reduced

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)
variable {w u : Indices}

theorem Side.flat (x : Side.active w 0 s) : s.prev.length=s.count := by
  cases s with
  | empty => rfl
  | row r k =>
    have g : Family w 0 r := x
    simp [prev,count,g.leaf.2]

namespace Leaf

theorem correct (x : Block w a 0 r) (low : i < r.count) (done : Erased w u a i (w.map a)) :
    ∃ t : Part, Reduced w u 1 (r.part a) t free free [] ∧ Removed r.slots t.slots i (w.map (a+1+i)) := by
  obtain ⟨c,l,k,z,rfl,rfl⟩ := Window.key r low
  obtain ⟨block,read,rfl,rfl⟩ := rebuild c x done
  let old := c.wrap (.more .gap k (.one .gap))
  let row := c.wrap (.one .gap)
  have edit : Changed w u [a] := change x.hdr (x.hdr.count ▸ done)
  have before : (old.part a).pages=[a] := by simp only [old,Row.part,x.kids.leaf.1]
  have after : (row.part a).pages=[a] := by simp only [row,Row.part,block.kids.leaf.1]
  have custody : Recycled w u (old.part a).pages (row.part a).pages [] free free := by
    rw [before,after];exact ⟨edit,.refl _,.nil⟩
  have bound : w.map a ≤ u.map a+1 := by have := done.header; omega
  refine ⟨row.part a,⟨block.live,rfl,bound,custody⟩,c.left.prev,c.right.next,?_,?_,?_⟩
  · simp [read,Row.slots,Part.gap,List.append_assoc]
  · simp [row,Row.part,Row.slots,Part.gap]
  exact (Side.flat (c.family.mp x.kids).1).symm

end Leaf

end ViveProofs.Libraries.BTree.Pages
