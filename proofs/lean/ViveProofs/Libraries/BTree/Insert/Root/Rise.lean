-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Root.Start
import ViveProofs.Libraries.BTree.Insert.Root.Parent

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Entry.Needle v} {w : Indices} {t : Part} {s free : Supply}

def atop (x : Entry.Needle v) (root : Nat) (w : Indices) (free : Supply) (node : Nat) (b : Bank) :=
  (opened x root w free b).set 18 (reg node)

theorem rootSplit (g : Layout p q v.projection) (stock : Stock v t h s) (b : Block w a (h+1) (.one t))
    (added : Expansion v.nodes w [] t.pages (a::t.pages) free) (nine : w.map t.addr=9) :
    Runs p pol q m 21 (atop x t.addr w free a) (result x v.nodes t h m) := by
  let point : Site := ⟨a,0,t.addr,free.pick⟩
  obtain ⟨c,l,k,r,eq,src⟩ := full (i:=0) b (by omega) (by simp [Row.count]) nine free
  change Row.one t=c.wrap (.one (Merge.child point l k r)) at eq
  change Split.Full w point c h l k r at src
  have tree : (Row.one t).part a=Merge.tree point c l k r := congrArg (fun u : Row => u.part a) eq
  have keys : (Merge.tree point c l k r).slots=t.slots := by rw [←tree];rfl
  have pages : (Merge.tree point c l k r).pages=a::t.pages := by rw [←tree];rfl
  have pool : Pool w ([]++(Merge.tree point c l k r).pages) free := by rw [pages];exact added.pool
  have few : (Merge.tree point c l k r).slots.length ≤ v.cells.size := by rw [keys,stock.length];exact v.length
  have reserved := added.edit.size ▸ stock.reserved
  obtain ⟨_,_,_,mem,ran,u,rfl,rfl,same,pair,extra⟩ :=
    Split.split (m:=m) (pol:=pol) g.split src rfl pool reserved (Allowance.root few)
  subst mem
  let z := point.tree c l k r
  have one : u.map z.addr=1 := by
    change u.map point.parent=1
    have before : w.map point.parent=0 := b.hdr.count
    rw [src.count] at before
    rw [pair.header]
    omega
  have done : Completed v.nodes u t z h (h+1) (free.next w) :=
    ⟨⟨pair.parent.live,fun _ => by omega,extra.unique⟩,.inr rfl,Merge.order.symm.trans keys,added.trans (pages ▸ extra)⟩
  intro frame
  refine At.call g.links.split (g.body.site 21) (changePages u (free.next w)) ran rfl (Resident.restore_three rfl) ?_
  refine At.write (g.body.site 22) 6 a.toUInt64 rfl ?_
  exact At.rebase (begin_ g stock done (by omega)) rfl

end ViveProofs.Libraries.BTree.Insert
