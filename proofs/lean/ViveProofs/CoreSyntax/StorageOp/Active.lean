-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Deferred.Checked

/-! Each active spelling belongs to its catalog section and
    reaches an explicit case of the ordinary resolver. If a
    shape fails, the delegated reader also refuses it. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Active (c : Section) (k : String) :=
  (∃ f ∈ c.families, k ∈ f.verbs) ∧ Direct k ∧ ¬Deferred k

instance : Decidable (Active c k) := by unfold Active; infer_instance

private theorem catalog :
    ∀ s ∈ sections, ∀ f ∈ s.families, ∀ k ∈ f.verbs, Vive.Source.StorageOp.group? k = some s.group := by
  decide +kernel

namespace Active

theorem group (h : Active c k) (mem : c ∈ sections) :
    Vive.Source.StorageOp.group? k = some c.group := by
  obtain ⟨f,hs,hk⟩ := h.1
  exact catalog c mem f hs k hk

theorem avoids (h : Active c k) (no : ¬Active c name) : k ≠ name := fun eq => no (eq ▸ h)

theorem excluded (h : Active c k) : ¬Deferred k := h.2.2

theorem ordinary (h : Active c k) :
    Vive.Core.Check.resolveOp p s (k::args) = Vive.Core.Check.resolveOrdinaryOp p s (k::args) :=
  h.2.1.ordinary

end Active
end ViveProofs.CoreSyntax.StorageOp
