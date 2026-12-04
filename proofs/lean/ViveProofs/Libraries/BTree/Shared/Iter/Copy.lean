-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Copy

def code (copy : String) : List Instr :=
  [.step (.unpack 1 [5, 6]) 1 1,
   .step (.call copy [] [0, 5, 3] []) 2 6,
   .step (.set 4 (.reg 6)) 3 3,
   .step (.pack 2 [3, 4]) 4 4,
   .step (.pack 1 [5, 6]) 5 5,
   .ret true,
   .step (.pack 1 [5, 6]) 7 7,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 4 (Clone.Layout p)

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 code 4 (Clone.inspect p)

def args (v : Arena) (x : Interval) (s : Paths) (out : Option Paths) := Iter.args v x s (Iter.result v x out)

theorem worker (g : Layout p q) (ok : Ready v x s) :
    ∃ cost out mem, Returns p pol cost (Machine.frame q (args v x s none)) m out.isSome
      (args v x s out) mem ∧ Clone.Response v x s pol m out mem := by
  obtain ⟨_,out,mem,run_,resp⟩ := Clone.worker (m:=m) (pol:=pol) g.inner ok
  let a := Range.image v x s
  let i := x.length.toUInt64
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (args v x s none)) m out.isSome (args v x s out) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=7) (s:=(Bank.empty.set 0 (ref v.object)).set 1 (some (Iter.image v x s))) ?_ rfl
    refine Records.unpack (g.body.site 0) [a,.word i] rfl ?_
    refine At.call g.target (g.body.site 1) (·.set 3 (Range.result v x out)) run_ rfl (by exact Nat.le_refl 3)
      (restore_set (by simp) rfl) ?_
    cases out with
    | none =>
      refine Records.pack (g.body.site 6) [a,.word i] rfl ?_
      exact At.finish (g.body.site 7) (args v x s none) rfl ⟨rfl,rfl,rfl⟩
    | some t =>
      refine At.write (g.body.site 2) 4 i rfl ?_
      refine Records.pack (g.body.site 3) [Range.image v x t,.word i] rfl ?_
      refine Records.pack (g.body.site 4) [a,.word i] rfl ?_
      exact At.finish (g.body.site 5) (args v x s (some t)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,out,mem,ran,resp⟩

end Copy

end Iter

end Shared

end ViveProofs.Libraries.BTree
