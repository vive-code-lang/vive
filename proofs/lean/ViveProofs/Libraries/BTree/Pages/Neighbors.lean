-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Site

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

def Site.pair (x : Site) (l : Row) (slot : Nat) (r : Row) := Row.more (l.part x.left) slot (.one (r.part x.right))
def Site.addresses (x : Site) := [x.parent,x.left,x.right]
def Site.tree (x : Site) (c : Window) (l : Row) (k : Nat) (r : Row) :=
  (c.wrap (x.pair l k r)).part x.parent

/-- The three edited pages are disjoint from each other and
    from the parent context and both sets of descendants. -/
structure Neighbors (w : Indices) (x : Site) (c : Window) (h : Nat) (l : Row) (k : Nat) (r : Row) : Prop where
  parent : Block w x.parent (h+1) (c.wrap (x.pair l k r))
  pos : c.left.count = x.pos
  left : Block w x.left h l
  right : Block w x.right h r
  unique : (x.tree c l k r).pages.Nodup

theorem Site.pageOrder (x : Site) (c : Window) (l : Row) (k : Nat) (r : Row) :
    (x.tree c l k r).pages.Perm (x.addresses ++ (c.left.pages ++ l.pages ++ r.pages ++ c.right.pages)) := by
  simp only [tree,addresses,Row.part,Window.pages,pair,Row.pages,List.cons_append,List.nil_append,List.append_assoc]
  apply List.Perm.cons
  refine List.perm_middle.trans (List.Perm.cons _ ?_)
  rw [←List.append_assoc]
  exact List.perm_middle.trans (by simp [List.append_assoc])

theorem Site.clear {x : Site} {c : Window} {l r : Row} (unique : (x.tree c l k r).pages.Nodup) :
    Clear (c.rest ++ l.pages ++ r.pages) x.addresses := by
  have good := (x.pageOrder c l k r).nodup_iff.mp unique
  simp only [Site.addresses,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at good
  intro a mem
  simp only [Window.rest,List.mem_append] at mem
  have all_ : a ∈ c.left.pages ++ l.pages ++ r.pages ++ c.right.pages := by
    simp only [List.mem_append]
    rcases mem with ((a|b)|d)|e <;> simp_all
  simp only [Site.addresses,List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl)
  · exact good.1.2.2 all_
  · exact good.2.1.2 all_
  exact good.2.2.1 all_

namespace Neighbors

variable {w : Indices} {x : Site} {c : Window} {l r : Row} (s : Neighbors w x c h l k r)
include s

theorem header : w.map x.parent = x.pos+1+c.right.count := by
  simpa [Window.count,Site.pair,Row.count,s.pos] using s.parent.hdr.count

theorem key : x.slot w = k := by
  have g := (c.read.mp s.parent.read).2.1.key 0 (by simp [Site.pair,Row.count])
  simpa [Site.slot,Site.point,s.pos,Site.pair,Row.key] using g

theorem edges : w.map (x.point+10)=x.left ∧ w.map (x.point+11)=x.right := by
  have g := (c.read.mp s.parent.read).2.1
  have a := g.child 0 (by omega) (by omega)
  have b := g.child 1 (by simp [Site.pair,Row.count]) (by omega)
  rw [s.pos] at a b
  exact ⟨a,b⟩

theorem lower : 4 ≤ l.count ∧ 4 ≤ r.count := by
  have both := (c.family.mp s.parent.kids).2.1
  have a : 4 ≤ w.map x.left := (both 0 (by omega)).2 (by omega)
  have b : 4 ≤ w.map x.right := (both 1 (by simp [Site.pair,Row.count])).2 (by omega)
  exact ⟨s.left.hdr.count ▸ a,s.right.hdr.count ▸ b⟩

theorem distinct : (x.addresses ++ (c.left.pages ++ l.pages ++ r.pages ++ c.right.pages)).Nodup :=
  (x.pageOrder c l k r).nodup_iff.mp s.unique

theorem room (width : w.size < UInt64.size) : x.Room w := by
  have good := s.distinct
  simp only [Site.addresses,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at good
  exact ⟨width,s.parent.hdr.toExtent,s.left.hdr.toExtent,s.right.hdr.toExtent,
    good.1.1,good.1.2.1,good.2.1.1,by rw [s.header];omega,s.parent.hdr.count ▸ s.parent.hdr.bound⟩

theorem clear : Clear (c.rest ++ l.pages ++ r.pages) x.addresses := Site.clear s.unique

theorem remaining : Clear c.rest x.addresses ∧ Clear l.pages x.addresses ∧ Clear r.pages x.addresses :=
  ⟨fun a hit => s.clear a (by simp [hit]),fun a hit => s.clear a (by simp [hit]),
    fun a hit => s.clear a (by simp [hit])⟩

end Neighbors

end ViveProofs.Libraries.BTree.Pages
