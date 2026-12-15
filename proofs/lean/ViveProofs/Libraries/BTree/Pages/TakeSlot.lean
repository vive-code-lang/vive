-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Taken
import ViveProofs.Libraries.BTree.Pages.Shrink.Worker
import ViveProofs.Libraries.BTree.Sparse

namespace ViveProofs.Libraries.BTree.Pages.TakeSlot

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (shrink : String) : List Instr :=
  [.step (.call shrink [] [0, 3, 4] []) 1 5,
   .step (.store 1 (.reg 6) (.reg 5)) 2 5,
   .step (.bin .add 5 (.reg 6) (.lit 1)) 3 3,
   .step (.stake 2 (.reg 6) 7) 4 5,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  root : Target p
  proof : Shrink.Layout root.proc
  body : Body q (code root.name) 0

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  return ⟨t,← Shrink.inspect t.proc,(← body? q (code t.name) 0).down⟩

def args (v : Arena) (w : Indices) (a f slot : Nat) :=
  #[w.slot,v.links.slot,some v.entries,reg a,reg f,word v.free,reg slot,none]
def fields (out : Arena) (slot : Nat) (item : Value) :=
  #[out.nodes.slot,out.links.slot,some out.entries,reg out.root,word out.freeNode,word out.free,reg slot,some item]
def post (v : Arena) (i : Nat) (m : Memory) : Post := fun b ys after =>
  ∃ out, b=true ∧ ys=fields out (v.slot i) (v.pair i) ∧ after=m ∧ Taken v out i

private def bank (v : Arena) (w : Indices) (a f slot : Nat) :=
  let s := ((Bank.empty.set 0 w.slot).set 1 v.links.slot).set 2 (some v.entries)
  (((s.set 3 (reg a)).set 4 (reg f)).put 5 v.free).set 6 (reg slot)

theorem worker (g : Layout p q) (s : Placed v a h) (space : v.cells.size ≤ v.links.size) (live : i<v.n)
    (red : Reduced v.nodes w (h+1) a b v.freeNode.toNat f old)
    (gone : Removed a.slots b.slots i (v.slot i)) :
    Produces p pol (Machine.frame q (args v w b.addr f (v.slot i))) m (post v i m) := by
  have size : w.size < UInt64.size := red.custody.edit.size ▸ v.words
  have fit := red.custody.free_.fit (UInt64.toNat_lt v.freeNode) size
  obtain ⟨_,_,_,mem,run_,u,c,d,head,fresh,rfl,rfl,same,reset⟩ :=
    Shrink.worker (p:=p) (pol:=pol) (m:=m) g.proof red.live (red.custody.unique s.root.distinct) size fit
  subst mem
  have width : u.size < UInt64.size := reset.custody.edit.size ▸ size
  let out := update v i live u width c.addr head
  have result : Taken v out i := take s space live red gone reset width
  let edit (t : Bank) := ((t.set 0 u.slot).set 3 (reg c.addr)).set 4 (reg head)
  refine Produces.start g.body (n:=8) (s:=bank v w b.addr f (v.slot i)) ?_ rfl
  refine At.call g.root (g.body.site 0) edit run_ rfl (restore_three rfl) ?_
  refine Indices.store (g.body.site 1) v.links (i:=v.slot i) (j:=v.free.toNat) rfl rfl
    (by rw [show v.free.toNat.toUInt64=v.free from UInt64.ofNat_toNat];rfl)
    (Nat.lt_of_lt_of_le (v.inside live) space) (v.slot_fit live) ?_
  refine At.bin (g.body.site 2) (add (v.slot i) 1) rfl ?_
  refine Sparse.takeItem (u:=Sparse.init v) (v.resident _ live) live (g.body.site 3) rfl rfl ?_
  exact At.finish (g.body.site 4) (fields out (v.slot i) (v.pair i)) rfl ⟨out,rfl,rfl,rfl,result⟩

end ViveProofs.Libraries.BTree.Pages.TakeSlot
