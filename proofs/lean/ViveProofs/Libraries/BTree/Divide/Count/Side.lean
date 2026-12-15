-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Border
import ViveProofs.Libraries.BTree.Divide.Count.Finish

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v} {r : Row}

theorem direction (g : Layout p q v.projection) (b : Block v.nodes a h r) (low : i≤r.count)
    (fit : v.root<UInt64.size) (whole : a=v.root → lo=0 ∧ r.slots.length=v.n)
    (next : ∀ side, Runs p pol q m x 21 (page x (border v lo r side) side a r.count i)) :
    Runs p pol q m x 19 (page x (border v lo r up) up a r.count i) := by
  have := b.hdr.size
  have := b.hdr.bound
  have := v.words
  intro frame
  refine Resident.testEq (g.body.site 19) (i:=a) rfl rfl (by omega) fit ?_ ?_
  · intro root
    obtain ⟨first,last⟩ := whole root
    have zero (side : Bool) : border v lo r side=0 := by simp [border,first,last]
    let side := decide (r.count-i<i)
    have more := next side
    rw [zero] at more ⊢
    refine lt (g.body.site 20) (l:=r.count-i) (r:=i) (by omega) (by omega) rfl rfl ?_
    exact At.rebase more rfl
  intro _
  exact next up frame

theorem visit (g : Layout p q v.projection) (b : Block v.nodes a h r) (live : v.n≠0)
    (low : i≤r.count) (range : within x lo r i) (bound : lo+r.slots.length≤v.n)
    (next : h≠0 → Runs p pol q m x 28 (marked x (border v lo r up+separators r i up) up a r.count i)) :
    Runs p pol q m x 21 (page x (border v lo r up) up a r.count i) := by
  have := b.hdr.size
  let n := border v lo r up
  have chosen : (if up.toNat.toUInt64=0 then i else r.count-i)=separators r i up := by cases up <;> rfl
  intro frame
  refine At.set (g.body.site 21) n.toUInt64 rfl ?_
  refine Resident.choose (g.body.site 22) (x:=up.toNat.toUInt64) (v:=0) (i:=i) (j:=r.count-i) rfl rfl rfl rfl ?_
  rw [chosen]
  refine At.bin (g.body.site 23) (add n (separators r i up)) rfl ?_
  refine At.bin (g.body.site 24) (add a 10) rfl ?_
  refine v.load (g.body.site 25) (i:=a+10) (by omega) rfl rfl rfl ?_
  refine testZero (g.body.site 26) (v.nodes.sized (a+10)) rfl ?_ ?_
  · intro off
    have leaf : h=0 := by by_cases z : h=0;exact z;exact (b.edge z off).elim
    subst h
    have len := b.kids.leaf.2
    have flat := b.kids.flatRank low
    have eq : n+separators r i up=portion x up := by
      unfold within at range
      unfold n border separators portion
      cases up <;> simp <;> omega
    rw [eq]
    refine At.endLoans (g.body.site 63) rfl ?_
    refine At.jump (g.body.site 27) ?_
    exact At.rebase (finish g live up) rfl
  intro on
  exact At.rebase (next (fun h => on (b.hdr.marker h))) rfl

end ViveProofs.Libraries.BTree.Divide.Count
