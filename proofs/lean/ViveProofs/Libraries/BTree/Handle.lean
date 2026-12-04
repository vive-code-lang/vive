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
  apply StructuralKeys.Owned.returns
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
  [.step (.bin .sub 3 (.reg 1) (.lit 1)) 1 1,
   .step (.borrow 4 0 ⟨true,[1]⟩) 2 2,
   .step (.borrowCell 2 4 (.reg 3)) 5 7,
   .ret true,
   .ret false,
   .step (.endLoans [4]) 6 6,
   .jump 3,
   .step (.endLoans [4]) 8 8,
   .jump 4]

def args (v : Arena) (i : Nat) (out : Option Value) := #[ref v.object,reg (handle v.toStore i),out]

theorem worker {v : Arena} (b : Body q code 2) (low : i < v.n) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v i none)) m true (args v i (ref (v.pair i))) m := by
  apply StructuralKeys.Owned.returns
  let s := (Bank.empty.set 0 (ref v.object)).set 1 (reg (handle v.toStore i))
  refine Produces.start b (n:=5) (s:=s) ?_ rfl
  refine At.compute (b.site 0) 3 (dec (v.slot i)) rfl ?_
  refine At.borrow (b.site 1) v.entries rfl ?_
  refine v.toStore.borrow (b.site 2) low (.inl rfl) rfl ?_
  let after := (s.set 2 (ref (v.pair i))).set 3 (reg (v.slot i))
  refine At.advance (b.site 5) (t:=after) (ok:=true) (after:=m) rfl (At.jump (b.site 6) ?_)
  exact At.finish (b.site 3) (args v i (ref (v.pair i))) rfl ⟨rfl,rfl,rfl⟩

end Handle

end ViveProofs.Libraries.BTree
