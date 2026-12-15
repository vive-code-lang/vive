-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Reduced
import ViveProofs.Libraries.BTree.Pages.Prepare.Position

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

theorem Window.select (r : Row) (low : i ≤ r.count) :
    ∃ c : Window, r=c.wrap (.one (r.child i)) ∧ c.left.count=i := by
  obtain ⟨c,s,eq,pos⟩ := Window.edge r low
  have at_ : r.child i=s := by rw [eq,←pos];exact (Prepare.single c s).1
  exact ⟨c,by rw [at_];exact eq,pos⟩

theorem Window.clear (c : Window) (nd : ((c.wrap (.one s)).part a).pages.Nodup) :
    a ∉ s.pages ∧ s.pages.Nodup ∧ Clear c.rest s.pages := by
  simp only [Row.part,Window.pages,Row.pages,List.nodup_cons,List.mem_append,not_or] at nd
  have outer := List.pairwise_append.mp nd.2
  have inner := List.pairwise_append.mp outer.1
  refine ⟨nd.1.1.2,inner.2.1,fun i mem sub => ?_⟩
  cases List.mem_append.mp mem with
  | inl left => exact inner.2.2 _ left _ sub rfl
  | inr right => exact outer.2.2 _ (List.mem_append_right _ sub) _ right rfl

theorem Row.uniqueChild (r : Row) (nd : (r.part a).pages.Nodup) (low : i ≤ r.count) :
    (r.child i).pages.Nodup := by
  obtain ⟨c,eq,_⟩ := Window.select r low
  rw [eq] at nd
  exact (c.clear nd).2.1

/-- Restore a parent after changing one child at its existing
    address. The parent's keys and other children are untouched. -/
theorem Window.reattach (c : Window) (b : Block w a h (c.wrap (.one s))) (nd : ((c.wrap (.one s)).part a).pages.Nodup)
    (g : Reduced w u h s t f head fresh) (room : 5 ≤ w.map s.addr) :
    Block u a h (c.wrap (.one t)) ∧
    Recycled w u ((c.wrap (.one s)).part a).pages ((c.wrap (.one t)).part a).pages fresh f head := by
  obtain ⟨off,_,safe⟩ := c.clear nd
  have e := g.custody.edit
  have limit : c.left.count+0+c.right.count ≤ 9 := by simpa [Row.count] using b.hdr.bound
  have size : (c.wrap (.one s)).count = (c.wrap (.one t)).count := by simp [Row.count]
  have keep := e.kept _ b.hdr.toExtent off
  have hdr : Header u a h (c.wrap (.one t)).count := size ▸ b.hdr.moved e off
  have at_ := (c.read.mp b.read).2.1
  have edge : Read u (a+c.left.count) h (.one t) := by
    apply Read.one
    intro on
    rw [g.addr,keep _ (by omega) (by omega)]
    exact at_.child 0 (by omega) on
  have contents := c.replace b.read edge (.fixed keep limit)
  have children := c.rejoin b.kids e safe (.one (g.ready room))
  refine ⟨⟨hdr,contents,children⟩,?_⟩
  simpa only [Row.part,Window.pages,Row.pages,List.cons_append] using
    g.custody.surround (a::c.left.pages) c.right.pages

theorem Window.removed {s t : Part} (c : Window) (hit : Removed s.slots t.slots i slot) :
    Removed (c.wrap (.one s)).slots (c.wrap (.one t)).slots (c.left.prev.length+i) slot := by
  simpa only [Window.slots,Row.slots] using hit.surround c.left.prev c.right.next

end ViveProofs.Libraries.BTree.Pages
