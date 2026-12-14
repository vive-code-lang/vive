-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Project.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Project

namespace Clone

def code (copy : String) : List Instr :=
  [.step (.unpack 1 [4]) 1 1,
   .step (.call copy [] [0, 4, 3] []) 2 5,
   .step (.pack 2 [3]) 3 3,
   .step (.pack 1 [4]) 4 4,
   .ret true,
   .step (.pack 1 [4]) 6 6,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 2 (Iter.Copy.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 code 2 (Iter.Copy.inspect p)

theorem worker (g : Layout p q) (ready : Ready v x s) :
    ∃ cost t mem, Returns p pol cost (Machine.frame q (args v x s none)) m t.isSome
      (args v x s ((Iter.result v x t).map wrap)) mem ∧ Range.Clone.Response v x s pol m t mem := by
  obtain ⟨_,t,mem,run_,receipt⟩ := Iter.Copy.worker (m:=m) (pol:=pol) g.inner ready
  let val := Iter.image v x s
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m t.isSome
      (args v x s ((Iter.result v x t).map wrap)) mem := by
    apply Produces.returns
    refine Produces.start g.body (n:=5) (s:=(Bank.empty.set 0 (ref v.object)).set 1 (some (wrap val))) ?_ rfl
    refine Records.unpack (g.body.site 0) [val] rfl ?_
    refine At.call g.target (g.body.site 1) (·.set 3 (Iter.result v x t)) run_ rfl (restore_set rfl) ?_
    cases t with
    | none =>
      refine Records.pack (g.body.site 5) [val] rfl ?_
      exact At.finish (g.body.site 6) (args v x s none) rfl ⟨rfl,rfl,rfl⟩
    | some u =>
      let other := Iter.image v x u
      refine Records.pack (g.body.site 2) [other] rfl ?_
      refine Records.pack (g.body.site 3) [val] rfl ?_
      exact At.finish (g.body.site 4) (args v x s (some (wrap other))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,_,ran,receipt⟩

end Clone

end Project

end Iter

end Shared

end ViveProofs.Libraries.BTree
