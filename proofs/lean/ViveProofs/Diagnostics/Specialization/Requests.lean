-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Sites.Concrete
import ViveProofs.Cost.KeyRequests.Bounds

/-! A demanded structural helper has a reachable operand in the discovered instance list. -/
namespace ViveProofs.Diagnostics.Specialization
open Vive.Core

open KeyLower
open Cost.KeyRequests (Direct Demand receipt)

/-- The check of an entry or a reachable generic instance requests a traversal. -/
def Dependency (g : Checked) (root : String) :=
  ∃ all, concreteInstances g root = .ok all ∧ ∃ key, Direct g all key

def noKeys (g : Checked) := g.procs.all fun q => q.code.toList.all (fun op => (Requests.workerOperand? op).isNone)

theorem noKeys.independent (no : noKeys g) : ¬Dependency g root := by
  rintro ⟨_,_,_,_,_,_,q,chosen,_,⟨_,_,ins,_,row,hit⟩,_⟩
  have valid := List.all_eq_true.mp no _ (KeyLower.procedure_member chosen)
  have op := List.all_eq_true.mp valid ins (by simpa using Array.mem_of_getElem? row)
  simp [hit] at op

theorem required {s : Sites.Recheck g root inst} (selected : concreteInstances g root = .ok inst)
    (keys : s.keys ≠ []) : Dependency g root := by
  refine ⟨inst,selected,?_⟩
  have origin {k} (d : Demand g inst k) : ∃ first, Direct g inst first := by
    induction d with
    | direct first => exact ⟨_,first⟩
    | child _ _ _ ih => exact ih
  obtain ⟨key,hit⟩ := List.exists_mem_of_ne_nil _ keys
  exact origin (((receipt s.requested).exact_ key).mp hit)

end ViveProofs.Diagnostics.Specialization
