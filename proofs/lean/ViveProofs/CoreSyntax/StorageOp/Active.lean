-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Key.Checked

/-! Each active spelling belongs to its catalog section and
    reaches an explicit case of the ordinary resolver. If a
    shape fails, the delegated reader also refuses it. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Active (c : Section) (k : String) :=
  (∃ f ∈ c.families, k ∈ f.verbs) ∧ Direct k ∧ ¬Deferred k

instance : Decidable (Active c k) := by unfold Active; infer_instance

namespace Active

theorem avoids (h : Active c k) (no : ¬Active c name) : k ≠ name := fun eq => no (eq ▸ h)

theorem refused (h : Active c k) :
    Vive.Core.Check.resolveKeyOrWordOp p s (k::args) = .ok op ↔ False := by
  rw [Key.resolve_iff]
  refine iff_false_intro ?_
  intro ok
  obtain ⟨_,_,eq,t⟩ := Key.tagged ok
  cases eq; exact h.2.2 t

theorem ordinary (h : Active c k) :
    Vive.Core.Check.resolveOp p s (k::args) = Vive.Core.Check.resolveOrdinaryOp p s (k::args) :=
  h.2.1.ordinary

end Active
end ViveProofs.CoreSyntax.StorageOp
