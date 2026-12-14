-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory
import ViveProofs.Libraries.BTree.Model.Tree

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

def code : List Instr :=
  [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1,
   .step (.scalar 4 (.project 0 ⟨true,[3]⟩)) 2 2,
   .step (.load 5 3 (.reg 4)) 3 20,
   .step (.cmp .eq (.reg 5) (.lit 0)) 21 5,
   .ret false,
   .step (.bin .add 6 (.reg 4) (.lit 10)) 6 6,
   .step (.load 7 3 (.reg 6)) 7 22,
   .step (.cmp .eq (.reg 7) (.lit 0)) 8 14,
   .step (.select .eq 8 (.reg 1) (.lit 0) (.lit 1) (.reg 5)) 9 9,
   .step (.bin .add 10 (.reg 4) (.reg 8)) 10 10,
   .step (.load 9 3 (.reg 10)) 23 24,
   .step (.borrow 11 0 ⟨true,[1]⟩) 12 12,
   .step (.borrowCell 2 11 (.reg 9)) 25 26,
   .ret true,
   .step (.cmp .eq (.reg 1) (.lit 0)) 15 17,
   .step (.set 4 (.reg 7)) 16 16,
   .jump 19,
   .step (.bin .add 12 (.reg 6) (.reg 5)) 18 18,
   .step (.load 4 3 (.reg 12)) 19 27,
   .jump 2,
   .step (.endLoans [3]) 4 4,
   .step (.endLoans [3]) 4 4,
   .step (.endLoans [3]) 4 4,
   .step (.endLoans [3]) 11 11,
   .step (.endLoans [3]) 4 4,
   .step (.endLoans [11]) 13 13,
   .step (.endLoans [11]) 4 4,
   .step (.endLoans [3]) 4 4]

abbrev Layout (_ : Checked) (q : CheckedProc) := PLift (Body q code 10)

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := body? q code 10

def endpoint (last : UInt64) (lo hi : Nat) := if lo < hi then some (if last = 0 then lo else hi-1) else none

def args (v : Arena) (last : UInt64) (out : Option Value) := #[ref v.object,word last,out]
def slots (v : Arena) (last : UInt64) (s : Bank) := ((s.set 0 (ref v.object)).put 1 last).set 2 none
def start (v : Arena) (last : UInt64) (addr : Nat) (s : Bank) :=
  ((slots v last s).set 3 (ref v.table)).set 4 (reg addr)
def node (v : Arena) (last : UInt64) (addr count : Nat) (s : Bank) := (start v last addr s).set 5 (reg count)
def branch (v : Arena) (last : UInt64) (t : Node v a lo hi) (s : Bank) :=
  ((node v last a t.count s).set 6 (reg (a+10))).set 7 (reg (t.child 0))

def result (v : Arena) (last : UInt64) (m : Memory) (rank : Option Nat) : Post := fun ok fields after =>
  ok = rank.isSome ∧ fields = args v last (binding v.toStore rank) ∧ after = m

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (last : UInt64)
    (rank : Option Nat) (pc : Nat) (s : Bank) := At p pol q 13 pc m s (result v last m rank)

def Route (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (v : Arena) (last : UInt64) (addr lo hi : Nat) :=
  ∀ s, PC p pol q m v last (endpoint last lo hi) 2 (start v last addr s)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}
  {addr lo hi depth i : Nat} (g : Layout p q) (v : Arena) (last : UInt64)

include g

theorem missing (site : q.code[pc]? = some (.step (.endLoans [3]) 4 4)) (s : Bank) :
    PC p pol q m v last none pc ((slots v last s).set 3 (ref v.table)) := by
  refine At.clear site 3 rfl ?_
  exact At.finish (g.down.site 4) (args v last none) rfl ⟨rfl,rfl,rfl⟩

private theorem chosen (at_ : v.Points addr i) (s : Bank) :
    PC p pol q m v last (some i) 10 (((slots v last s).set 3 (ref v.table)).set 10 (reg addr)) := by
  refine v.load (g.down.site 10) at_.inside at_.equal rfl rfl ?_
  refine At.clear (g.down.site 23) 3 rfl ?_
  refine At.borrow (g.down.site 11) v.entries rfl ?_
  refine v.toStore.borrow (g.down.site 12) at_.rank (.inl rfl) rfl ?_
  refine At.clear (g.down.site 25) 11 rfl ?_
  exact At.finish (g.down.site 13) (args v last (ref (v.pair i))) rfl ⟨rfl,rfl,rfl⟩

theorem resident (t : Node v addr lo hi) (nz : t.count ≠ 0)
    (stop : ∀ i, i ≤ t.count → t.left i = t.right i) (s : Bank) :
    PC p pol q m v last (endpoint last lo hi) 8 (node v last addr t.count s) := by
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
  refine Resident.choose (g.down.site 8) (x:=last) (v:=0) (i:=1) (j:=t.count) rfl rfl rfl rfl ?_
  refine At.bin (g.down.site 9) (add addr k) rfl ?_
  exact At.rebase (chosen g v last at_) rfl

end Edge

end ViveProofs.Libraries.BTree
