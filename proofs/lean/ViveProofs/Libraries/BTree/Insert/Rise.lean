-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Correct
import ViveProofs.Libraries.BTree.Insert.Model

namespace ViveProofs.Libraries.BTree.Insert

open Pages
open Resident.Stable (Indices)
variable {w u : Indices} {x : Site} {c : Window} {r l : Row}

def site (a : Nat) (r : Row) (i : Nat) (s : Supply) : Site := ⟨a,i,(r.child i).addr,s.pick⟩

theorem full (b : Block w a (h+1) r) (low : i ≤ r.count) (small : r.count < 9)
    (hit : w.map (r.child i).addr=9) (s : Supply) :
    let x := site a r i s
    ∃ c l k t, r=c.wrap (.one (Merge.child x l k t)) ∧ Split.Full w x c h l k t := by
  obtain ⟨c,shape,j⟩ := Window.select r low
  obtain ⟨node,eq,kid⟩ := (b.kids i low).1.unpack
  have nine : node.count=9 := kid.hdr.count.symm.trans hit
  obtain ⟨l,k,t,split,lc⟩ := node.cut (i:=4) (by omega)
  rw [split] at nine eq kid
  rw [Row.count_join] at nine
  have form : r=c.wrap (.one (Merge.child (site a r i s) l k t)) := shape.trans (congrArg (fun y => c.wrap (.one y)) eq)
  have room : w.map a < 9 := b.hdr.count ▸ small
  exact ⟨c,l,k,t,form,form ▸ b,kid,j,room,lc,by omega⟩

theorem rise (b : Split.Full w x c h l k r) (pair : Neighbors u x c h l k r)
    (more : Expansion w u outside (Merge.tree x c l k r).pages (x.tree c l k r).pages free) :
    Prepared w u outside (h+2) (Merge.tree x c l k r) (x.tree c l k r) free := by
  have count : w.map x.parent ≤ u.map x.parent := by rw [b.count,pair.header];omega
  exact ⟨pair.parent.live,rfl,count,Merge.order.symm,more⟩

theorem Prepared.stock (g : Prepared w u outside h s t free) (old : Allowance w outside s cap) :
    Allowance u outside t cap := by
  have := g.count
  unfold Allowance at old ⊢
  rw [g.slots]
  omega

/-- The same interval now covers the left half, promoted
    median, and right half in that order. -/
theorem raised (pos : c.left.count=x.pos) :
    let old := c.wrap (.one (Merge.child x l k r))
    let now := c.wrap (x.pair l k r)
    x.pos < now.count ∧ (now.child x.pos).addr=x.left ∧ (now.child (x.pos+1)).addr=x.right ∧
      old.start x.pos=now.start x.pos ∧ old.stop x.pos=now.stop (x.pos+1) := by
  have src := Prepare.single c (Merge.child x l k r)
  rw [pos] at src
  have lo := Prepare.lower (l:=l) (r:=r) (k:=k) (back:=false) pos
  have hi := Prepare.upper (l:=l) (r:=r) (k:=k) (back:=true) pos
  refine ⟨?_,Prepare.choose (back:=false) pos,Prepare.choose (back:=true) pos,src.2.1.trans lo.symm,?_⟩
  · simp only [Window.count,Site.pair,Row.count,pos];omega
  rw [src.2.2]
  simpa [Lend.pos,Merge.child,Row.part,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hi.symm

end ViveProofs.Libraries.BTree.Insert
