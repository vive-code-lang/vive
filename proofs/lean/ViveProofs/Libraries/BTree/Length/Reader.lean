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

def args (v : Arena) (size : Option Value) := #[ref v.object,size]

theorem count (g : Body q code 1) (v : Arena) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (args v none)) m true (args v (reg v.n)) m := by
  apply Produces.returns
  refine Produces.start g (n:=3) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
  refine At.borrow (g.site 0) v.entries rfl ?_
  refine At.write (g.site 1) 1 v.n.toUInt64 rfl ?_
  refine Resident.dropRef (g.site 2) v.entries rfl ?_
  exact At.finish (g.site 3) (args v (reg v.n)) rfl ⟨rfl,rfl,rfl⟩

end Length

end ViveProofs.Libraries.BTree
