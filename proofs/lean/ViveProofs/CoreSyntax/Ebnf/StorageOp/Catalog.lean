-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageOp.Families

/-! The typed value grammar and the catalog of physical operand
    roles recognize the same complete word sequences. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageOp
open CoreSyntax.StorageOp (Section sections Form)
open Grammar.Rule (ref)

theorem Link.category (s : Link g) (known : c ∈ sections) : Accepts g (useSection c) ws ↔ c.accepts ws := by
  rw [useSection,reference (s.group known),shape,alternativesOf]
  simp only [Section.accepts,Section.families,s.family]

theorem Link.form_iff (s : Link g) : Accepts g (ref "storage-value") ws ↔ Form ws := by
  rw [reference (s.forms "storage-value" values (.head _)),values,alternativesOf]
  exact ⟨fun ⟨c,h,words⟩ => ⟨c,h,(s.category h).mp words⟩,fun ⟨c,h,words⟩ => ⟨c,h,(s.category h).mpr words⟩⟩

end ViveProofs.CoreSyntax.Ebnf.StorageOp
