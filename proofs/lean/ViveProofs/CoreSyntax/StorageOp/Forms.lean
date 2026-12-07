-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Family

/-! Operand roles of typed storage instructions. The first word
    chooses a family. Byte-field access and optional arguments
    can give a verb several source forms. -/
namespace ViveProofs.CoreSyntax.StorageOp

export Vive.Source.StorageOp (family wordOps integerOps laneOps floatOps dataOps
  referenceOps byteOps arrayOps bufferOps slotOps moreOps sections)

def Form (ws : List String) := ∃ s ∈ sections, s.accepts ws

instance : Decidable (Form ws) := by unfold Form; infer_instance

theorem Form.verb (h : Form (key::args)) : Vive.Source.StorageOp.isVerb key := by
  obtain ⟨s,hs,f,hf,hit,_⟩ := h
  exact Vive.Source.StorageOp.isVerb_iff.mpr ⟨s,hs,f,hf,hit⟩

end ViveProofs.CoreSyntax.StorageOp
