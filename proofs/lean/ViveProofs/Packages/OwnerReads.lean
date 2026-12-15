-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StorageInputs.Permissions
import Vive.Core.ScalarInputs.Requests

namespace Vive.Core.StorageInputs

private theorem publication_reviewed (ok : ({} : Reader p).preserves q (candidates (.indexed p) q) width i) :
    review (.indexed p) q i = none := by
  unfold review
  split
  · rfl
  · rename_i possible
    change (if (candidates (.indexed p) q).slots.get.any (fun slots => !slots.contains i)
      then true else _) = true at ok
    rw [if_neg possible] at ok
    split at ok
    · contradiction
    · exact Option.isNone_iff_eq_none.mp ok
    · apply verified
      rw [← ScalarInputs.Forwarded.plan_eq]
      exact ok

/-- Both publication paths establish the same plan as a declared read. -/
theorem published (h : r ∈ permissions ({} : Reader p) q) :
    ∃ s, q.decl.args[r.position]? = some s ∧ s.live ∧ s.ty.owns ∧
      !exclusive q.decl s ∧ ReadPlan (.indexed p) q r.position := by
  obtain ⟨⟨s,i⟩,slot,passed⟩ := List.mem_filterMap.mp h
  simp [guard,and_assoc,Option.bind_eq_some,eligible,ownedInput,permission?] at passed
  obtain ⟨live,owns,_,role,checked,_,rfl⟩ := passed
  exact ⟨s,List.mk_mem_zipIdx_iff_getElem?.mp slot,live,owns,by simpa using role,
    reviewed (publication_reviewed checked)⟩

end Vive.Core.StorageInputs
