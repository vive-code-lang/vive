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
  [.step (.call name [] [0,1] []) 1 1, .ret true]

theorem forward (t : Target p) (g : Body q (wrapper t.name) 0)
    (ran : Returns p pol fuel (Machine.frame t.proc #[obj,none]) m true #[obj,val] m) :
    ∃ cost, Returns p pol cost (Machine.frame q #[obj,none]) m true #[obj,val] m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g (n:=2) (s:=Bank.empty.set 0 obj) ?_ rfl
  refine At.call t (g.site 0) (·.set 1 val) ran rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  exact At.finish (g.site 1) #[obj,val] rfl ⟨rfl,rfl,rfl⟩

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
  body : Body q (wrapper target.name) 0
  callee : Body target.proc code 1

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let t ← target p q 0
  return ⟨t,(← body? q (wrapper t.name) 0).down,(← body? t.proc code 1).down⟩

theorem worker (g : Layout p q) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m true (args v (reg v.n)) m := by
  obtain ⟨_,ran⟩ := count (p:=p) (m:=m) (pol:=pol) g.callee v
  exact forward g.target g.body ran

end Length

end ViveProofs.Libraries.BTree
