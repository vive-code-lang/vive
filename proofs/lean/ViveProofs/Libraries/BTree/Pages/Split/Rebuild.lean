-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Halves
import ViveProofs.Libraries.BTree.Pages.Split.Open
import ViveProofs.Libraries.BTree.Pages.Merge.Rebuild

namespace ViveProofs.Libraries.BTree.Pages.Split

open Resident.Stable (Indices)
variable {w u : Indices} {x : Site} {c : Window} {l r : Row}

/-- The old parent has room for the promoted separator.
    Only the right page is new. -/
structure Full (w : Indices) (x : Site) (c : Window) (h : Nat) (l : Row) (k : Nat) (r : Row) : Prop where
  parent : Block w x.parent (h+1) (c.wrap (.one (Merge.child x l k r)))
  child : Block w x.left h (l.join k r)
  pos : c.left.count=x.pos
  small : w.map x.parent < 9
  left : l.count=4
  right : r.count=4

theorem Full.count (f : Full w x c h l k r) : w.map x.parent=x.pos+c.right.count := by
  simpa [Window.count,Row.count,f.pos] using f.parent.hdr.count

theorem Full.room (f : Full w x c h l k r) (fit : w.size < UInt64.size) (area : Extent w x.right)
    (unique : (x.tree c l k r).pages.Nodup) : Room w x := by
  have nd := (x.pageOrder c l k r).nodup_iff.mp unique
  simp only [Site.addresses,List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or] at nd
  exact ⟨fit,f.parent.hdr.toExtent,f.child.hdr.toExtent,area,nd.1.1,nd.1.2.1,nd.2.1.1,by rw [f.count];omega,f.small⟩

theorem rebuild (f : Full w x c h l k r) (room : Room w x) (nd : (x.tree c l k r).pages.Nodup)
    (done : result x w u) : Neighbors u x c h l k r := by
  have edit := footprint room done
  obtain ⟨v,t,cp,gap,rfl⟩ := done
  let u := finish x w t
  obtain ⟨⟨lh,a⟩,rh,b⟩ := halves room cp gap f.child f.left f.right
  have clear := Site.clear nd
  have left : Block u x.left h l := ⟨lh,a,f.child.kids.before.moved edit (fun i hit => clear i (by simp [hit]))⟩
  have right : Block u x.right h r := ⟨rh,b,f.child.kids.after.moved edit (fun i hit => clear i (by simp [hit]))⟩
  have onLeft : Ready u (h+1) (l.part x.left) :=
    ⟨left.live,fun _ => by change 4 ≤ u.map x.left;rw [left.hdr.count,f.left];decide⟩
  have onRight : Ready u (h+1) (r.part x.right) :=
    ⟨right.live,fun _ => by change 4 ≤ u.map x.right;rw [right.hdr.count,f.right];decide⟩
  have p := openRow room cp gap
  have n := f.count
  have bound := f.small
  have grow : (c.wrap (x.pair l k r)).count=w.map x.parent+1 := by
    simp only [Window.count,Site.pair,Row.count,f.pos];omega
  have hdr : Header u x.parent (h+1) (c.wrap (x.pair l k r)).count :=
    ⟨room.root.moved edit.toSame,by omega,p.count.trans grow.symm,by omega⟩
  have kid := (c.read.mp f.parent.read).2.1.child 0 (by omega) (by omega)
  rw [f.pos] at kid
  have middle := f.child.read.middle
  rw [f.left] at middle
  have patch : Read u (x.parent+c.left.count) (h+1) (x.pair l k r) := by
    rw [f.pos]
    exact Read.fork (fun _ => p.left.trans kid) (p.key.trans middle) (fun _ => p.right)
  have read := c.replace f.parent.read patch (by
    rw [f.pos,show c.right.count=w.map x.parent-x.pos by omega]
    exact p.border _)
  exact ⟨⟨hdr,read,c.rejoin f.parent.kids edit (fun i hit => clear i (by simp [hit])) (Family.fork onLeft onRight)⟩,
    f.pos,left,right,nd⟩

end ViveProofs.Libraries.BTree.Pages.Split
