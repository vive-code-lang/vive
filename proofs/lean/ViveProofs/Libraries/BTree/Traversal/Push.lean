-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Tape
import ViveProofs.Libraries.BTree.Memory

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

namespace Push

def code : List Instr :=
  [.step (.store 0 (.reg 1) (.reg 2)) 1 5,
   .step (.bin .add 1 (.reg 1) (.lit 1)) 2 2,
   .step (.store 0 (.reg 1) (.reg 3)) 3 5,
   .step (.bin .add 1 (.reg 1) (.lit 1)) 4 4,
   .ret true,
   .ret false]

def args (t : Tape) (a i : Nat) := #[t.path.slot,reg t.used,reg a,reg i]

theorem worker (body : Body q code 0) (t : Tape) (a i : Nat) (fit : t.path.size < UInt64.size) (room : t.used+2 ≤ t.path.size) :
    ∃ cost, Returns p pol cost (Machine.frame q (args t a i)) m true (args (t.push a i) a i) m := by
  let s := (((Bank.empty.set 0 t.path.slot).set 1 (reg t.used)).set 2 (reg a)).set 3 (reg i)
  let output := t.path.write t.used a
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n:=4) (s:=s) ?_ rfl
  refine Indices.store (body.site 0) t.path (i:=t.used) (j:=a) rfl rfl rfl (by omega) (by omega) ?_
  refine At.compute (body.site 1) 1 (inc t.used) rfl ?_
  refine Indices.store (body.site 2) output (i:=t.used+1) (j:=i) rfl rfl rfl
    (by simp only [output,Indices.size_write]; omega) (by omega) ?_
  refine At.compute (body.site 3) 1 (inc (t.used+1)) rfl ?_
  exact At.finish (body.site 4) (args (t.push a i) a i) rfl ⟨rfl,rfl,rfl⟩

theorem room {r : Region} {t : Tape} (h : r.Ready t pos) (space : Region.space r t z) (live : 0 < z) : t.used+2 ≤ t.path.size := by
  have := h.length
  unfold Region.space at space
  omega

end Push

end Traversal

end ViveProofs.Libraries.BTree
