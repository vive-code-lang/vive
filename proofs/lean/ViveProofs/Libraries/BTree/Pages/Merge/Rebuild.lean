-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Merge.Close
import ViveProofs.Libraries.BTree.Pages.Merge.Join
import ViveProofs.Libraries.BTree.Pages.Neighbors

namespace ViveProofs.Libraries.BTree.Pages.Merge

open Resident.Stable (Indices)

def child (x : Site) (l : Row) (k : Nat) (r : Row) := (l.join k r).part x.left
def tree (x : Site) (c : Window) (l : Row) (k : Nat) (r : Row) :=
  (c.wrap (.one (child x l k r))).part x.parent

variable {w u : Indices} {x : Site} {c : Window} {l r : Row}

theorem order : (tree x c l k r).slots = (x.tree c l k r).slots := by
  simp [tree,Site.tree,child,Site.pair,Row.part,Row.slots]

theorem pages : (x.tree c l k r).pages.Perm (x.right :: (tree x c l k r).pages) := by
  have move := List.perm_middle (a:=x.right) (l₁:=x.parent :: (c.left.pages ++ x.left :: l.pages))
    (l₂:=r.pages ++ c.right.pages)
  simpa [tree,Site.tree,child,Site.pair,Row.part,Row.pages,List.append_assoc] using move

/-- The separator moves down, preserving the entire in-order
    sequence. Right joins the free list. The parent may now be
    a transient root with a single child. -/
theorem rebuild (s : Neighbors w x c h l k r) (width : w.size < UInt64.size) (fit : free < UInt64.size)
    (lc : l.count=4) (rc : r.count=4) (done : result x w u free) :
    Changed w u x.addresses ∧ u.map x.right=free ∧
    Block u x.parent (h+1) (c.wrap (.one (child x l k r))) ∧ Block u x.left h (l.join k r) := by
  obtain ⟨v,t,copy,shift,rfl⟩ := done
  let u := close x w t free
  have room := s.room width
  have a := fullEdit room copy
  have b := closed room copy shift fit
  have edit : Changed w u x.addresses := (a.enlarge (ys:=x.addresses) (by simp [Site.addresses])).trans
    (b.edit.enlarge (by simp [Site.addresses]))
  obtain ⟨hdr,layout⟩ := join room copy s.left s.right lc rc
  rw [s.key] at hdr layout
  have miss : x.left ∉ [x.parent,x.right] := by simp [Ne.symm room.pl,room.lr]
  obtain ⟨outer,left,right⟩ := s.remaining
  have branch : Block u x.left h (l.join k r) :=
    ⟨hdr.moved b.edit miss,layout.page hdr b.edit miss,(s.left.kids.moved edit left).join (s.right.kids.moved edit right)⟩
  have ready : Ready u (h+1) (child x l k r) :=
    ⟨branch.live,fun _ => by change 4 ≤ u.map x.left;rw [branch.hdr.count,Row.count_join,lc,rc];decide⟩
  have lo := room.low
  have hi := room.bound
  have n := s.header
  have pos := s.pos
  have shrink : (c.wrap (.one (child x l k r))).count=w.map x.parent-1 := by
    simp only [Window.count,Row.count];omega
  have head : Header u x.parent (h+1) (c.wrap (.one (child x l k r))).count :=
    ⟨room.root.moved edit.toSame,by omega,b.count.trans shrink.symm,by omega⟩
  have mid : Read u (x.parent+c.left.count) (h+1) (.one (child x l k r)) := by
    apply Read.one
    intro _
    rw [pos]
    exact b.child.trans s.edges.1
  have read := c.replace s.parent.read mid (by
    rw [s.pos,show c.right.count=w.map x.parent-1-x.pos by omega]
    exact b.border _)
  exact ⟨edit,b.free_,⟨head,read,c.rejoin s.parent.kids edit outer (.one ready)⟩,branch⟩

end ViveProofs.Libraries.BTree.Pages.Merge
