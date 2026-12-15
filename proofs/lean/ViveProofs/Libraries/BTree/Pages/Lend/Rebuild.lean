-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Transfer
import ViveProofs.Libraries.BTree.Pages.Lend.Rows

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Resident.Stable (Indices)
variable {w u : Indices} {x : Site} {z : Turn} {c : Window} {back : Bool}

private theorem border (s : Adjacent x z w back c h) (g : Cells x back w u) :
    Border w u x.parent (h+1) c.left.count c.right.count 1 1 := by
  have n := s.header
  have pos := s.pos
  have width : w.map x.parent ≤ 9 := s.parent.hdr.count ▸ s.parent.hdr.bound
  have pt : x.point=x.parent+x.pos := rfl
  exact ⟨fun _ lo => g.root _ (by omega) (by omega) (by omega),
    fun _ lo _ => g.root _ (by omega) (by omega) (by omega),
    fun _ lo => g.root _ (by omega) (by omega) (by omega),
    fun _ lo _ => g.root _ (by omega) (by omega) (by omega)⟩

/-- Only the owner of the pivot subtree changes. A rotation
    preserves both page identities and leaves no underfilled child. -/
theorem rebuild (s : Adjacent x z w back c h) (width : w.size < UInt64.size)
    (four : w.map (child x back)=4) (live : 4 < count x back w) (done : result x back w u) :
    Changed w u x.addresses ∧ Adjacent x z u (!back) c h ∧ u.map (child x back)=5 := by
  have room := s.room width
  have size := sizes s four live
  have edit := footprint room size.max_ done
  obtain ⟨g,less,five⟩ := transfer room size.max_ done
  obtain ⟨lh,rh⟩ := headers s room size g edit.toSame less five
  obtain ⟨la,ra⟩ := readBoth s room size g
  obtain ⟨lf,rf⟩ := families s edit
  let a := z.left (!back)
  let b := z.right (!back)
  let k := z.key (!back)
  have left : Block u x.left h a := ⟨lh,la,lf⟩
  have right : Block u x.right h b := ⟨rh,ra,rf⟩
  have l : Ready u (h+1) (a.part x.left) := ⟨left.live,fun _ => lh.count ▸ size.low.1⟩
  have r : Ready u (h+1) (b.part x.right) := ⟨right.live,fun _ => rh.count ▸ size.high.1⟩
  have caps := room.bound
  have low := room.low
  have pt : x.point=x.parent+x.pos := rfl
  have len : (c.wrap (x.pair a k b)).count = w.map x.parent := by
    simp [s.header,s.pos,Site.pair,Row.count]
  have hdr : Header u x.parent (h+1) (c.wrap (x.pair a k b)).count :=
    ⟨room.root.moved edit.toSame,by omega,(g.root _ (by omega) (by omega) (by omega)).trans len.symm,by omega⟩
  have mid : Read u (x.parent+c.left.count) (h+1) (x.pair a k b) := by
    rw [s.pos]
    apply Read.fork
    · exact fun _ => (g.root _ (by omega) (by omega) (by omega)).trans s.edges.1
    · exact g.parent.trans (original s).key
    exact fun _ => (g.root _ (by omega) (by omega) (by omega)).trans s.edges.2
  have book : Block u x.parent (h+1) (c.wrap (x.pair a k b)) :=
    ⟨hdr,c.replace s.parent.read mid (border s g),c.rejoin s.parent.kids edit s.remaining.1 (Family.fork l r)⟩
  exact ⟨edit,⟨book,s.pos,left,right,z.pages.nodup_iff.mp s.unique⟩,five⟩

end ViveProofs.Libraries.BTree.Pages.Lend
