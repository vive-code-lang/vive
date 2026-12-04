-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Handle
import ViveProofs.Libraries.BTree.Model.Tree

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

open Resident (dropRef)

def code (nodes lookup : String) : List Instr :=
  [.step (.call nodes [] [0, 3, 7] []) 1 1,
   .step (.load 4 3 (.reg 7)) 2 19,
   .step (.cmp .eq (.reg 4) (.lit 0)) 19 3,
   .step (.bin .add 8 (.reg 7) (.lit 10)) 4 4,
   .step (.load 5 3 (.reg 8)) 5 19,
   .step (.cmp .eq (.reg 5) (.lit 0)) 12 6,
   .step (.cmp .eq (.reg 1) (.lit 0)) 7 9,
   .step (.set 7 (.reg 5)) 8 8,
   .jump 1,
   .step (.bin .add 8 (.reg 8) (.reg 4)) 10 10,
   .step (.load 7 3 (.reg 8)) 11 19,
   .jump 1,
   .step (.select .eq 9 (.reg 1) (.lit 0) (.lit 1) (.reg 4)) 13 13,
   .step (.bin .add 8 (.reg 7) (.reg 9)) 14 14,
   .step (.load 6 3 (.reg 8)) 15 19,
   .step (.drop 3) 16 16,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 17 17,
   .step (.call lookup [] [0, 6, 2] []) 18 20,
   .ret true,
   .step (.drop 3) 20 20,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  nodes : Target p
  lookup : Target p
  child : Body nodes.proc Nodes.code 0
  handle : Body lookup.proc Handle.code 2
  body : Body q (code nodes.name lookup.name) 7

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let n ← target p q 0
  let h ← target p q 17
  return ⟨n,h,(← body? n.proc Nodes.code 0).down,(← body? h.proc Handle.code 2).down,(← body? q (code n.name h.name) 7).down⟩

def endpoint (last : UInt64) (lo hi : Nat) := if lo < hi then some (if last = 0 then lo else hi-1) else none

def args (v : Arena) (last : UInt64) (out : Option Value) := #[ref v.object,word last,out]
def slots (v : Arena) (last : UInt64) (s : Bank) := ((s.set 0 (ref v.object)).put 1 last).set 2 none
def start (v : Arena) (last : UInt64) (addr : Nat) (s : Bank) :=
  ((slots v last s).set 3 (ref v.table)).set 7 (reg addr)
def node (v : Arena) (last : UInt64) (addr count : Nat) (s : Bank) := (start v last addr s).set 4 (reg count)
def branch (v : Arena) (last : UInt64) (t : Node v a lo hi) (s : Bank) :=
  ((node v last a t.count s).set 8 (reg (a+10))).set 5 (reg (t.child 0))

def result (v : Arena) (last : UInt64) (m : Memory) (rank : Option Nat) : Post := fun ok fields after =>
  ok = rank.isSome ∧ fields = args v last (binding v.toStore rank) ∧ after = m

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (last : UInt64)
    (rank : Option Nat) (pc : Nat) (s : Bank) := At p pol q 10 pc m s (result v last m rank)

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (last : UInt64) (addr lo hi : Nat) :=
  ∀ s, PC p pol q m v last (endpoint last lo hi) 1 (start v last addr s)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {addr lo hi depth i : Nat} (g : Layout p q) (v : Arena) (last : UInt64)

include g

theorem missing (s : Bank) : PC p pol q m v last none 19 ((slots v last s).set 3 (ref v.table)) := by
  refine dropRef (g.body.site 19) v.table rfl ?_
  exact At.finish (g.body.site 20) (args v last none) rfl ⟨rfl,rfl,rfl⟩

private theorem chosen (at_ : v.Points addr i) (s : Bank) :
    PC p pol q m v last (some i) 14 (((slots v last s).set 3 (ref v.table)).set 8 (reg addr)) := by
  obtain ⟨_,got⟩ := Handle.worker (v:=v) (pol:=pol) (m:=m) g.handle at_.rank
  refine v.load (g.body.site 14) at_.inside at_.equal rfl rfl ?_
  refine dropRef (g.body.site 15) v.table rfl ?_
  refine At.compute (g.body.site 16) 6 (inc (v.slot i)) rfl ?_
  refine At.call g.lookup (g.body.site 17) (·.set 2 (ref (v.pair i))) got rfl
    (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  exact At.finish (g.body.site 18) (args v last (ref (v.pair i))) rfl ⟨rfl,rfl,rfl⟩

theorem resident (t : Node v addr lo hi) (nz : t.count ≠ 0)
    (stop : ∀ i, i ≤ t.count → t.left i = t.right i) (s : Bank) :
    PC p pol q m v last (endpoint last lo hi) 12 (node v last addr t.count s) := by
  have low : 0 < t.count := by omega
  have pos : lo < hi := by have := t.inside 0 low; omega
  have first : t.rank 0 = lo := by simpa [Node.left,Node.right,low] using (stop 0 (Nat.zero_le _)).symm
  have end_ : t.rank (t.count-1)+1 = hi := by simpa [Node.left,Node.right,nz] using stop t.count (Nat.le_refl _)
  let i := if last = 0 then lo else hi-1
  let k := if last = 0 then 1 else t.count
  have at_ : v.Points (addr+k) i := by
    unfold k i
    split
    · simpa [first] using t.points low
    · simpa [show t.rank (t.count-1) = hi-1 by omega,show addr+1+(t.count-1)=addr+t.count by omega]
        using t.points (i:=t.count-1) (by omega)
  rw [endpoint,if_pos pos]
  refine Resident.choose (g.body.site 12) (x:=last) (v:=0) (i:=1) (j:=t.count) rfl rfl rfl rfl ?_
  refine At.compute (g.body.site 13) 8 (add addr k) rfl ?_
  exact At.rebase (chosen g v last at_) rfl

end Edge

end ViveProofs.Libraries.BTree
