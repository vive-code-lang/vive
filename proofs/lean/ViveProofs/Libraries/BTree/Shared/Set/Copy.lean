-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Set.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace SetCopy

def code (copy : String) : List Instr :=
  [.step (.borrow 5 0 ⟨true,[0]⟩) 1 1,
   .step (.unpack 1 [3]) 2 2,
   .step (.call copy [] [5, 3, 4] []) 3 7,
   .step (.pack 2 [4]) 4 4,
   .step (.pack 1 [3]) 5 5,
   .jump 10,
   .ret true,
   .step (.pack 1 [3]) 8 8,
   .jump 12,
   .ret false,
   .step (.endLoans [5]) 11 11,
   .jump 6,
   .step (.endLoans [5]) 13 13,
   .jump 9]

def args (v : Arena) (cur : Value) (out : Option Value) := #[loan v,some (wrap cur),out.map wrap]

theorem lift {out : Option Value} (v : Arena) (get : Target p) (w : Body q (code get.name) 3)
    (run_ : Returns p pol fuel (Machine.frame get.proc #[ref v.object,some s,none]) m out.isSome #[ref v.object,some s,out] mem) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v s none)) m out.isSome (args v s out) mem := by
  let init := (Bank.empty.set 0 (loan v)).set 1 (some (wrap s))
  apply StructuralKeys.Owned.returns
  refine Produces.start w (n:=6) (s:=init) ?_ rfl
  refine At.borrow (w.site 0) v.object rfl ?_
  refine Records.unpack (w.site 1) [s] rfl ?_
  refine At.call get (w.site 2) (·.set 4 out) run_ rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
  cases out with
  | none =>
    refine Records.pack (w.site 7) [s] rfl (At.jump (w.site 8) ?_)
    refine At.clear (w.site 12) 5 rfl (At.jump (w.site 13) ?_)
    exact At.finish (w.site 9) (args v s none) rfl ⟨rfl,rfl,rfl⟩
  | some t =>
    refine Records.pack (w.site 3) [t] rfl ?_
    refine Records.pack (w.site 4) [s] rfl (At.jump (w.site 5) ?_)
    refine At.clear (w.site 10) 5 rfl (At.jump (w.site 11) ?_)
    exact At.finish (w.site 6) (args v s (some t)) rfl ⟨rfl,rfl,rfl⟩

end SetCopy

end Shared

end ViveProofs.Libraries.BTree
