-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Set.Open

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace SetRead

def code (next : String) : List Instr :=
  [.step (.borrow 5 0 ⟨true,[0]⟩) 1 1,
   .step (.unpack 1 [3]) 2 2,
   .step (.call next [] [5, 3, 4] []) 3 8,
   .step (.borrow 2 4 ⟨true,[0]⟩) 4 4,
   .jump 11,
   .step (.pack 1 [3]) 6 6,
   .jump 13,
   .ret true,
   .step (.pack 1 [3]) 9 9,
   .jump 15,
   .ret false,
   .step (.endLoans [4]) 12 12,
   .jump 5,
   .step (.endLoans [5]) 14 14,
   .jump 7,
   .step (.endLoans [5]) 16 16,
   .jump 10]

def args (v : Arena) (cur : Value) (out : Option Value) := #[loan v,some (wrap cur),out]

theorem lift (v : Arena) (get : Target p) (w : Body q (code get.name) 3)
    (run_ : Returns p pol fuel (Machine.frame get.proc #[ref v.object,some s,none]) m rank.isSome
      #[ref v.object,some t,binding v.toStore rank] m) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v s none)) m rank.isSome (args v t (member v.toStore rank)) m := by
  let init := (Bank.empty.set 0 (loan v)).set 1 (some (wrap s))
  apply StructuralKeys.Owned.returns
  refine Produces.start w (n:=6) (s:=init) ?_ rfl
  refine At.borrow (w.site 0) v.object rfl ?_
  refine Records.unpack (w.site 1) [s] rfl ?_
  refine At.call get (w.site 2) (fun b => (b.set 3 (some t)).set 4 (binding v.toStore rank)) run_ rfl
    (by exact Nat.le_refl 3) (restore_pair (by simp) (by simp) rfl) ?_
  cases rank with
  | none =>
    refine Records.pack (w.site 8) [t] rfl (At.jump (w.site 9) ?_)
    refine At.clear (w.site 15) 5 rfl (At.jump (w.site 16) ?_)
    exact At.finish (w.site 10) (args v t none) rfl ⟨rfl,rfl,rfl⟩
  | some i =>
    refine At.borrow (w.site 3) (v.key i) rfl (At.jump (w.site 4) ?_)
    refine At.clear (w.site 11) 4 rfl (At.jump (w.site 12) ?_)
    refine Records.pack (w.site 5) [t] rfl (At.jump (w.site 6) ?_)
    refine At.clear (w.site 13) 5 rfl (At.jump (w.site 14) ?_)
    exact At.finish (w.site 7) (args v t (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩

end SetRead

end Shared

end ViveProofs.Libraries.BTree
