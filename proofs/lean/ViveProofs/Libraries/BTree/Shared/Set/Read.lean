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
   .step (.call next [] [5, 3, 4] []) 3 6,
   .step (.borrow 2 4 ⟨true,[0]⟩) 8 8,
   .step (.pack 1 [3]) 9 9,
   .ret true,
   .step (.pack 1 [3]) 10 10,
   .ret false,
   .step (.endLoans [4]) 4 4,
   .step (.endLoans [5]) 5 5,
   .step (.endLoans [5]) 7 7]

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
    refine Records.pack (w.site 6) [t] rfl ?_
    refine At.clear (w.site 10) 5 rfl ?_
    exact At.finish (w.site 7) (args v t none) rfl ⟨rfl,rfl,rfl⟩
  | some i =>
    refine At.borrow (w.site 3) (v.key i) rfl ?_
    refine At.clear (w.site 8) 4 rfl ?_
    refine Records.pack (w.site 4) [t] rfl ?_
    refine At.clear (w.site 9) 5 rfl ?_
    exact At.finish (w.site 5) (args v t (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩

end SetRead

end Shared

end ViveProofs.Libraries.BTree
