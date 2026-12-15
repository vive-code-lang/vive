-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Prepare.Position
import ViveProofs.Libraries.BTree.Pages.Merge.Correct
import ViveProofs.Libraries.BTree.Pages.Lend.Rebuild

namespace ViveProofs.Libraries.BTree.Pages.Prepare

open Resident.Stable (Indices)
variable {x : Site} {c : Window} {l r : Row} {w u : Indices} {back : Bool}

theorem joined (s : Neighbors w x c h l k r) (g : Merge.Merged x c h l k r w u free)
    (a : l.count=4) (b : r.count=4) :
    Descent w u x.parent h (c.wrap (x.pair l k r)) (c.wrap (.one (Merge.child x l k r)))
      (Lend.pos x back) c.left.count free x.right [x.right] := by
  let t := Merge.child x l k r
  obtain ⟨addr,lo,hi⟩ := single c t
  have next : ((c.wrap (.one t)).child c.left.count).addr = x.left := by rw [addr];rfl
  have size : t.slots.length=l.slots.length+1+r.slots.length := by
    simp [t,Merge.child,Row.part];omega
  change Descent _ _ _ _ _ (c.wrap (.one t)) _ _ _ _ _
  refine ⟨g.parent,
    by simp [Row.count],?_,?_,Merge.order,?_,?_,g.custody⟩
  · rw [next,g.joined.hdr.count,Row.count_join,a,b];decide
  · simp only [Window.count,Row.count,Site.pair];omega
  · rw [lo,lower s.pos];split <;> omega
  rw [hi,upper s.pos,size];split <;> omega

theorem merged (s : Neighbors w x c h l k r) (g : Merge.Merged x c h l k r w u free)
    (a : l.count=4) (b : r.count=4) :
    post w x.parent h (c.wrap (x.pair l k r)) (Lend.pos x back) free m true
      (fields u x.parent (Lend.pos x back) x.right x.left) m := by
  let t := Merge.child x l k r
  exact ⟨u,c.wrap (.one t),c.left.count,x.right,[x.right],rfl,by rw [(single c t).1];rfl,rfl,joined s g a b⟩

theorem borrowed (s : Neighbors w x c h l k r) (width : w.size < UInt64.size)
    (four : w.map (Lend.child x back)=4) (live : 4 < Lend.count x back w) (done : Lend.result x back w u) :
    post w x.parent h (c.wrap (x.pair l k r)) (Lend.pos x back) free m true
      (fields u x.parent (Lend.pos x back) free (Lend.child x back)) m := by
  have active : 0 < (if back then l else r).count := by
    have := s.lower
    split <;> omega
  obtain ⟨z,rfl,rfl,rfl⟩ := Lend.Turn.isolate l r k back active
  obtain ⟨edit,t,e⟩ := Lend.rebuild s width four live done
  let row := z.row x c (!back)
  have addr : (row.child (Lend.pos x back)).addr=Lend.child x back := choose s.pos
  have pair : row.count=c.left.count+1+c.right.count := by simp [row,Lend.Turn.row,Site.pair,Row.count]
  refine ⟨u,row,Lend.pos x back,free,[],rfl,by rw [addr],rfl,t.parent,?_,by simp [addr,e],
    ?_,z.order,?_,?_,s.footprint edit,z.pages,.nil⟩
  · rw [pair,offset s.pos];cases back <;> simp <;> omega
  · rw [pair];simp [Site.pair,Row.count]
  · unfold row Lend.Turn.row
    rw [lower s.pos,lower s.pos]
    cases back <;> simp [Lend.Turn.left,Row.slots]
  unfold row Lend.Turn.row
  rw [upper s.pos,upper s.pos]
  cases back <;> simp [Lend.Turn.left,Lend.Turn.right,Row.slots] <;> omega

end ViveProofs.Libraries.BTree.Pages.Prepare
