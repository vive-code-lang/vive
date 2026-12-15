-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Neighbors
import ViveProofs.Libraries.BTree.Pages.Ranks

namespace ViveProofs.Libraries.BTree.Pages

def Site.at_ (base : Nat) (r : Row) (i : Nat) : Site :=
  ⟨base,i,(r.child i).addr,(r.child (i+1)).addr⟩

/-- Expose the two adjacent subtrees for any parent separator.
    No read or successful descent is assumed. -/
theorem Neighbors.find (b : Block w base (h+1) r) (unique : (r.part base).pages.Nodup) (live : i < r.count) :
    ∃ (c : Window) (l : Row) (k : Nat) (s : Row), let x := Site.at_ base r i
      r=c.wrap (x.pair l k s) ∧ Neighbors w x c h l k s := by
  obtain ⟨c,a,k,d,orig,pos⟩ := Window.key r live
  let x := Site.at_ base r i
  let mid := Row.more a k (.one d)
  have loc : r=c.wrap mid := orig
  have first : r.child i=a := by
    rw [loc,←pos,←Nat.add_zero c.left.count,c.child (i:=0) (by omega)]
    rfl
  have second : r.child (i+1)=d := by
    rw [loc,←pos,c.child (i:=1) (by simp [mid,Row.count])]
    rfl
  obtain ⟨l,le,lb⟩ := (b.kids i (by omega)).1.unpack
  obtain ⟨s,re,rb⟩ := (b.kids (i+1) (by omega)).1.unpack
  have val : r=c.wrap (x.pair l k s) := by
    rw [orig,first.symm.trans le,second.symm.trans re]
    rfl
  exact ⟨c,l,k,s,val,by rw [←val];exact b,pos,lb,rb,by unfold Site.tree;rw [←val];exact unique⟩

theorem Neighbors.footprint (_s : Neighbors w x c h l k r) (e : Changed w u x.addresses) :
    Changed w u (x.tree c l k r).pages :=
  e.enlarge fun _ mem => (x.pageOrder c l k r).mem_iff.mpr (List.mem_append_left _ mem)

end ViveProofs.Libraries.BTree.Pages
