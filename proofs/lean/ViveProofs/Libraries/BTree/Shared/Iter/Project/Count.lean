-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Project.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Project

namespace Count

def code (size : String) : List Instr :=
  [.step (.unpack 1 [3]) 1 1,
   .step (.call size [] [0, 3, 2] []) 2 4,
   .step (.pack 1 [3]) 3 3,
   .ret true,
   .step (.pack 1 [3]) 5 5,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (fun t => PLift (Body t Iter.Count.code 0))
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 code 1 (fun t => body? t Iter.Count.code 0)

theorem worker (g : Layout p q) (v : Arena) (x : Interval) (s : Paths) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m true (args v x s (reg x.length)) m := by
  obtain ⟨_,run_⟩ := Iter.Count.worker (p:=p) (m:=m) (pol:=pol) g.inner.down v x s
  let val := Iter.image v x s
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=4) (s:=(Bank.empty.set 0 (ref v.object)).set 1 (some (wrap val))) ?_ rfl
  refine Records.unpack (g.body.site 0) [val] rfl ?_
  refine At.call g.target (g.body.site 1) (·.set 2 (reg x.length)) run_ rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  refine Records.pack (g.body.site 2) [val] rfl ?_
  exact At.finish (g.body.site 3) (args v x s (reg x.length)) rfl ⟨rfl,rfl,rfl⟩

end Count

namespace Clone

def code (copy : String) : List Instr :=
  [.step (.unpack 1 [3]) 1 1,
   .step (.call copy [] [0, 3, 4] []) 2 5,
   .step (.pack 2 [4]) 3 3,
   .step (.pack 1 [3]) 4 4,
   .ret true,
   .step (.pack 1 [3]) 6 6,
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
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=5) (s:=(Bank.empty.set 0 (ref v.object)).set 1 (some (wrap val))) ?_ rfl
    refine Records.unpack (g.body.site 0) [val] rfl ?_
    refine At.call g.target (g.body.site 1) (·.set 4 (Iter.result v x t)) run_ rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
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
