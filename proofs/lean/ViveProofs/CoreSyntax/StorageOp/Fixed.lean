-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Forms

/-! A fixed-arity opcode occupies a section when the supplied
    arguments meet the roles assigned to its spelling. -/
namespace ViveProofs.CoreSyntax.StorageOp

def Fixed (s : Section) (key : String) (roles : List Role) :=
  ∃ f ∈ s.families, key ∈ f.verbs ∧ f.args = roles ∧ f.extra = none

instance : Decidable (Fixed s key rs) := by unfold Fixed; infer_instance

theorem Fixed.accepts (h : Fixed s k rs) (ok : Fits rs none ws) : s.accepts (k::ws) := by
  obtain ⟨f,mem,tag,hArgs,hExtra⟩ := h
  exact ⟨f,mem,tag,by rwa [hArgs,hExtra]⟩

end ViveProofs.CoreSyntax.StorageOp
