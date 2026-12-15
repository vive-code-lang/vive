-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.ChangeKey
import ViveProofs.Libraries.BTree.Pages.Extreme.Code

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

namespace Separator

def donor (last : Bool) (l r : Part) := if last then l else r
def left (last : Bool) (l t : Part) := if last then t else l
def right (last : Bool) (r t : Part) := if last then r else t
def row (last : Bool) (c : Window) (l r t : Part) (key : Nat) :=
  c.wrap (fork (left last l t) key (right last r t))

variable {c : Window} {w u : Indices} {last : Bool} {l r t : Part}

theorem attach (b : Block w a h (c.wrap (fork l k r))) (nd : ((c.wrap (fork l k r)).part a).pages.Nodup)
    (got : Reduced w u h (donor last l r) t f g fresh) (big : 5 ≤ w.map (donor last l r).addr) :
    Block u a h (row last c l r t k) ∧ Recycled w u ((c.wrap (fork l k r)).part a).pages
      ((row last c l r t k).part a).pages fresh f g := by
  cases last with
  | true =>
    rw [c.leftRow] at b nd
    have h := (c.aroundLeft k r).reattach b nd got big
    rw [←c.leftRow,←c.leftRow] at h
    exact h
  | false =>
    rw [c.rightRow] at b nd
    have h := (c.aroundRight l k).reattach b nd got big
    rw [←c.rightRow,←c.rightRow] at h
    exact h

theorem removed (e : Removed (donor last l r).slots t.slots (Extreme.index last (donor last l r).slots) slot) :
    Removed (c.wrap (fork l k r)).slots (row last c l r t slot).slots ((c.wrap (fork l k r)).stop c.left.count) k := by
  have at_ : (c.wrap (fork l k r)).stop c.left.count=c.left.prev.length+l.slots.length := by
    have g := c.stop (r:=fork l k r) (i:=0) (by omega)
    simpa [fork,Row.stop,Row.child] using g
  refine ⟨c.left.prev++l.slots,r.slots++c.right.next,by simp [fork,Row.slots,List.append_assoc],?_,by simp [at_]⟩
  cases last with
  | true =>
    have eq : l.slots=t.slots++[slot] := e.last
    simp [row,left,right,fork,Row.slots,eq,List.append_assoc]
  | false =>
    have eq : r.slots=slot::t.slots := e.first
    simp [row,left,right,fork,Row.slots,eq,List.append_assoc]

/-- Remove the resident separator, replacing its handle by the
    immediate predecessor or successor extracted from a child. -/
theorem replace (b : Block w a h (c.wrap (fork l k r))) (nd : ((c.wrap (fork l k r)).part a).pages.Nodup)
    (got : Reduced w u h (donor last l r) t f g fresh) (big : 5 ≤ w.map (donor last l r).addr)
    (fit : slot < UInt64.size)
    (e : Removed (donor last l r).slots t.slots (Extreme.index last (donor last l r).slots) slot) :
    ∃ x : Part, Reduced w (u.write (a+1+c.left.count) slot) (h+1) ((c.wrap (fork l k r)).part a) x f g fresh ∧
      Removed (c.wrap (fork l k r)).slots x.slots ((c.wrap (fork l k r)).stop c.left.count) k := by
  obtain ⟨interim,edited⟩ := attach b nd got big
  obtain ⟨block,write⟩ := c.changeKey (free:=g) interim (edited.unique nd) fit
  have ledger := edited.trans write nd
  let out := (row last c l r t slot).part a
  have same : w.map a=(u.write (a+1+c.left.count) slot).map a := by
    rw [b.hdr.count,block.hdr.count]
    simp [fork,Row.count]
  have bound : w.map a ≤ (u.write (a+1+c.left.count) slot).map a+1 := by omega
  exact ⟨out,⟨block.live,rfl,bound,ledger⟩,removed e⟩

end Separator

end ViveProofs.Libraries.BTree.Pages
