-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.TakeSlot

namespace ViveProofs.Libraries.BTree.Pages.TakeSlot

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def parts (v : Arena) :=
  [v.table,v.entries,.owner v.links.id_ v.links.table,.word v.root.toUInt64,.word v.topNode,
    .word v.freeNode,.word v.top,.word v.free]

def indices := [3,4,5,6,7,8,9,10]
def positions (j : Nat) := [3,5,4,6,8,10,j,2]

def current (v : Arena) (arg : Option Value) (nodes : Indices) (head j slot : Nat) (s : Bank) : Bank
  | 0 | 2 => none
  | 1 => arg
  | 3 => nodes.slot
  | 4 => some v.entries
  | 5 => v.links.slot
  | 6 => reg v.root
  | 7 => word v.topNode
  | 8 => reg head
  | 9 => word v.top
  | 10 => word v.free
  | i => if i=j then reg slot else s i

private def replace (out : Arena) (item : Value) (s : Bank) :=
  let s := (((s.set 3 out.nodes.slot).set 5 out.links.slot).set 4 (some out.entries)).set 6 (reg out.root)
  ((s.set 8 (word out.freeNode)).set 10 (word out.free)).set 2 (some item)

private theorem restore (s : Bank) (r : gatherArgs (packed 13 (replace out item s)) (positions j) = vals) :
    Restoration (packed 13 s) (positions j) vals (packed 13 (replace out item s)) := by
  refine restore_bank r ?_
  intro i miss
  simp only [positions,List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
  simp [replace,Bank.set,show 3≠i by omega,show 5≠i by omega,show 4≠i by omega,
    show 6≠i by omega,show 8≠i by omega,show 10≠i by omega,show 2≠i by omega]

/-- Endpoint extraction and keyed erasure use the same final
    transfer, with different registers for the removed handle. -/
theorem finish {P : Post} (t : Target p) (g : Layout p t.proc) (sel : j=11 ∨ j=12)
    (call : q.code[6]?=some (.step (.call t.name [] (positions j) []) 7 9))
    (pack : q.code[7]?=some (.step (.pack 0 indices) 8 8)) (ret_ : q.code[8]?=some (.ret true))
    (s : Placed v a h) (space : v.cells.size ≤ v.links.size) (live : i<v.n)
    (red : Reduced v.nodes w (h+1) a b v.freeNode.toNat f old)
    (gone : Removed a.slots b.slots i (v.slot i))
    (done : ∀ out, Taken v out i → P true #[some out.object,arg,some (v.pair i)] m) :
    ∀ start, At p pol q 13 6 m (current v arg w f j (v.slot i) start) P := by
  obtain ⟨_,_,_,mem,ran,out,rfl,rfl,same,proof⟩ := worker (pol:=pol) (m:=m) g s space live red gone
  subst mem
  rw [red.addr,s.addr] at ran
  intro start
  refine At.call t call (replace out (v.pair i)) ran (by rcases sel with rfl|rfl <;> rfl)
    (restore _ (by rcases sel with rfl|rfl <;> rfl)) ?_
  refine Records.pack pack (parts out) ?_ ?_
  · unfold parts
    rw [proof.topNode,proof.top]
    rfl
  exact At.finish ret_ #[some out.object,arg,some (v.pair i)] rfl (done out proof)

end ViveProofs.Libraries.BTree.Pages.TakeSlot
