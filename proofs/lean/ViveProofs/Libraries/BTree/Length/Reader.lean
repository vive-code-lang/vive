-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Length

def code : List Instr :=
  [.step (.borrow 2 0 ⟨true,[1]⟩) 1 1,
   .step (.slen 1 2) 2 2,
   .step (.drop 2) 3 3,
   .ret true]

def wrapper (name : String) : List Instr :=
  [.step (.call name [] [0, 2] []) 1 4,
   .step (.set 1 (.reg 2)) 2 2,
   .step (.clear 2) 3 3,
   .ret true,
   .ret false]

def args (v : Arena) (size : Option Value) := #[ref v.object,size]

theorem count (g : Body q code 1) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m true (args v (reg v.n)) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g (n:=3) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
  refine At.borrow (g.site 0) v.entries rfl ?_
  refine At.write (g.site 1) 1 v.n.toUInt64 rfl ?_
  refine Resident.dropRef (g.site 2) v.entries rfl ?_
  exact At.finish (g.site 3) (args v (reg v.n)) rfl ⟨rfl,rfl,rfl⟩

structure Layout (p : Checked) (q : CheckedProc) where
  target : Target p
  body : Body q (wrapper target.name) 1
  callee : Body target.proc code 1

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  return ⟨t,(← body? q (wrapper t.name) 1).down,(← body? t.proc code 1).down⟩

theorem worker (g : Layout p q) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m true (args v (reg v.n)) m := by
  obtain ⟨_,ran⟩ := count (p:=p) (m:=m) (pol:=pol) g.callee v
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 2 (reg v.n)) ran rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine At.write (g.body.site 1) 1 v.n.toUInt64 rfl ?_
  refine At.clear (g.body.site 2) 2 rfl ?_
  exact At.finish (g.body.site 3) (args v (reg v.n)) rfl ⟨rfl,rfl,rfl⟩

end Length

end ViveProofs.Libraries.BTree
