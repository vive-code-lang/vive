-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Root.Rise

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Entry.Needle v} {t : Part} {s : Supply}

def fresh (x : Entry.Needle v) (root : Nat) (w : Indices) (s : Supply) (b : Bank) :=
  (opened x root w s b).set 18 none

private theorem raiseRoot (g : Layout p q v.projection) (stock : Stock v t h s) (nine : v.nodes.map t.addr=9) :
    Runs p pol q m 18 (fresh x t.addr v.nodes s) (result x v.nodes t h m) := by
  obtain ⟨r,eq,b⟩ := stock.root.live.unpack
  have few : (r.part t.addr).slots.length ≤ v.cells.size := by rw [←eq,stock.length];exact v.length
  have room : 20*(t.pages.length+2) ≤ v.nodes.size := by
    have count := (Allowance.root (w:=v.nodes) few).room b
    rw [←eq] at count
    exact Nat.le_trans count stock.reserved
  have p' := stock.pool.allocate room
  obtain ⟨_,ran⟩ := New.worker (p:=p) (pol:=pol) (m:=m) g.page stock.pool room
  let a := s.pick
  let free := s.next v.nodes
  let w := New.blank v.nodes a
  obtain ⟨hit,branch,added⟩ := parent stock.root nine p'
  have size : w.size=v.nodes.size := (New.reset p'.address).1.size
  have fit : a+20 ≤ v.nodes.size := p'.address.size
  have := v.words
  intro frame
  let edit := fun b => (changePages w free b).set 18 (reg a)
  refine At.call g.links.page (g.body.site 18) edit ran rfl (Traversal.restore_four rfl) ?_
  refine At.bin (g.body.site 19) (add a 10) rfl ?_
  refine Indices.store (g.body.site 20) w (i:=a+10) (j:=t.addr) rfl rfl rfl (by omega) (by omega) ?_
  exact At.rebase (rootSplit g stock branch added hit) rfl

theorem descend (g : Layout p q v.projection) (stock : Stock v t h s) :
    Runs p pol q m 16 (fresh x v.root v.nodes s) (result x v.nodes t h m) := by
  obtain ⟨r,_,b⟩ := stock.root.live.unpack
  have := b.hdr.size
  have := b.hdr.count
  have := b.hdr.bound
  have := v.words
  rw [←stock.addr]
  intro frame
  refine Indices.load (g.body.site 16) v.nodes (i:=t.addr) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.body.site 17) (j:=9) rfl rfl (v.nodes.sized _) (by decide) ?_ ?_
  · intro full;exact At.rebase (raiseRoot g stock full) rfl
  intro spare
  have same : Completed v.nodes v.nodes t t h h s := ⟨stock.root,.inl rfl,rfl,.refl stock.pool⟩
  exact At.rebase (begin_ g stock same (by omega)) rfl

end ViveProofs.Libraries.BTree.Insert
