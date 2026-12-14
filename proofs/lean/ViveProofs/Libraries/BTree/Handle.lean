-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Nodes

def code : List Instr :=
  [.step (.borrow 1 0 ⟨true,[0]⟩) 1 1,
   .step (.scalar 2 (.project 0 ⟨true,[3]⟩)) 2 2,
   .ret true]

def args (v : Arena) (out root : Option Value) := #[ref v.object,out,root]

theorem worker (b : Body q code 0) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none none)) m true (args v (ref v.table) (reg v.root)) m := by
  apply Produces.returns
  refine Produces.start b (n:=3) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
  refine At.borrow (b.site 0) v.table rfl ?_
  refine At.write (b.site 1) 2 v.root.toUInt64 rfl ?_
  exact At.finish (b.site 2) (args v (ref v.table) (reg v.root)) rfl ⟨rfl,rfl,rfl⟩

end Nodes

/-- A zero handle marks exhaustion. Each other handle is a
    one-based slot identity, including a live resident at slot zero. -/
def handle (v : Store) (i : Nat) := v.slot i+1

theorem handle_fit (v : Store) (h : i < v.n) : handle v i < UInt64.size := Nat.lt_of_le_of_lt (v.inside h) v.width

namespace Handle

def code : List Instr :=
  [.step (.borrow 3 0 ⟨true,[1]⟩) 1 1,
   .step (.bin .sub 4 (.reg 1) (.lit 1)) 2 2,
   .step (.borrowCell 2 3 (.reg 4)) 5 6,
   .ret true,
   .ret false,
   .step (.endLoans [3]) 3 3,
   .step (.endLoans [3]) 4 4]

def args (v : Arena) (i : Nat) (out : Option Value) := #[ref v.object,reg (handle v.toStore i),out]

theorem worker {v : Arena} (b : Body q code 2) (low : i < v.n) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v i none)) m true (args v i (ref (v.pair i))) m := by
  apply Produces.returns
  let s := (Bank.empty.set 0 (ref v.object)).set 1 (reg (handle v.toStore i))
  refine Produces.start b (n:=5) (s:=s) ?_ rfl
  refine At.borrow (b.site 0) v.entries rfl ?_
  refine At.bin (b.site 1) (dec (v.slot i)) rfl ?_
  refine v.toStore.borrow (b.site 2) low (.inl rfl) rfl ?_
  refine At.clear (b.site 5) 3 rfl ?_
  exact At.finish (b.site 3) (args v i (ref (v.pair i))) rfl ⟨rfl,rfl,rfl⟩

/-- A zero handle addresses the largest word, beyond the end of every slot bank. -/
theorem empty (v : Arena) (b : Body q code 2) :
    ∃ fuel, Returns p pol fuel (Machine.frame q #[ref v.object,word 0,none]) m false #[ref v.object,word 0,none] m := by
  apply Produces.returns
  let s := (Bank.empty.set 0 (ref v.object)).put 1 0
  let last : UInt64 := 0 - 1
  let u := (s.set 3 (ref v.entries)).put 4 last
  have beyond : v.cells[last.toNat]? = none := getElem?_neg _ _ (by
    have eq : last.toNat = UInt64.size - 1 := by decide
    have := v.width
    omega)
  refine Produces.start b (n:=5) (s:=s) ?_ rfl
  refine At.borrow (b.site 0) v.entries rfl ?_
  refine At.write (b.site 1) 4 last rfl ?_
  refine At.advance (b.site 2) (ok:=false) (t:=u) (after:=m) ?_ ?_
  · change runOp pol (packed 5 u) m (.borrowCell 2 3 (.reg 4)) = .ok ⟨false,packed 5 u,m⟩
    have held : liveAt (packed 5 u) 3 = .ok (.reference v.entries) := rfl
    have idx : readArg (packed 5 u) (.reg 4) = .ok last := rfl
    simp [runOp,held,idx,Store.entries,beyond,bind,pure,Except.bind,Except.pure]
  refine At.clear (b.site 6) 3 rfl ?_
  exact At.finish (b.site 4) #[ref v.object,word 0,none] rfl ⟨rfl,rfl,rfl⟩

end Handle

end ViveProofs.Libraries.BTree
