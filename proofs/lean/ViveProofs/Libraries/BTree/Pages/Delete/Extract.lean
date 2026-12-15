-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Merge
import ViveProofs.Libraries.BTree.Pages.Separator

namespace ViveProofs.Libraries.BTree.Pages

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

theorem Binds.fits (order : Binds v lo xs) (mem : slot ∈ xs) : slot < UInt64.size := by
  induction xs generalizing lo with
  | nil => simp at mem
  | cons k ks ih =>
    rcases List.mem_cons.mp mem with rfl|more
    · rw [order.front]
      have := order.bound
      simp only [List.length_cons] at this
      exact v.slot_fit (by omega)
    exact ih order.tail more

namespace Delete

variable {v : Arena} {x : Entry.Needle v} {w : Indices} {r l : Row} {c : Window} {point : Site}
  {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def donor (point : Site) (l r : Row) (last : Bool) := Separator.donor last (l.part point.left) (r.part point.right)

private theorem distinct (s : Neighbors w point c h l k r) : (donor point l r last).pages.Nodup := by
  have nd := s.unique
  change ((c.wrap (fork _ k _)).part point.parent).pages.Nodup at nd
  cases last with
  | true =>
    rw [c.leftRow] at nd
    exact ((c.aroundLeft k _).clear nd).2.1
  | false =>
    rw [c.rightRow] at nd
    exact ((c.aroundRight _ k).clear nd).2.1

theorem extract (g : Layout p q v.projection) (s : Neighbors w point c h l k r) (last : Bool)
    (width : w.size < UInt64.size) (fit : f < UInt64.size) (big : 5 ≤ w.map (donor point l r last).addr)
    (order : Binds v.toStore lo (point.tree c l k r).slots)
    (yes : x.rank=some (lo+(c.wrap (point.pair l k r)).stop point.pos)) :
    ∃ (cost : Nat) (u : Indices) (head val : Nat), let addr := (donor point l r last).addr
      Returns p pol cost (Machine.frame g.links.extreme.proc (Extreme.args w addr last f)) m true
        (Extreme.fields u addr last head val) m ∧ u.size=w.size ∧
      post x root w (point.tree c l k r) (h+2) lo f m true
        (fields x (u.write (point.parent+1+point.pos) val) root head (some k)) m := by
  let which := donor point l r last
  have subtree : Live w (h+1) which := by cases last <;> first | exact s.left.live | exact s.right.live
  have live : 0 < w.map which.addr := Nat.lt_of_lt_of_le (by decide) big
  obtain ⟨cost,_,_,mem,ran,u,head,val,t,pages,rfl,rfl,same,red,hit⟩ :=
    Extreme.worker (pol:=pol) (m:=m) g.extreme last subtree (distinct s) width fit live
  subst mem
  have natural : val < UInt64.size := by
    apply order.fits
    have member : val ∈ which.slots := by obtain ⟨_,_,eq,_⟩ := hit;rw [eq];simp
    cases last <;> simp [which,donor,Separator.donor,Site.tree,Site.pair,Row.slots,Row.part] at * <;> simp [member]
  obtain ⟨z,out,removed⟩ := Separator.replace s.parent s.unique red big natural hit
  rw [s.pos] at out removed
  exact ⟨cost,u,head,val,ran,red.custody.edit.size,_,head,some k,z,pages,rfl,rfl,rfl,out,.hit yes removed⟩

end Delete

end ViveProofs.Libraries.BTree.Pages
