-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Selection
import ViveProofs.CoreSyntax.Physical.Nominal.Properties

/-! Every product member published by frontend declaration
    admission has its original lexical field name. Specialization
    changes the type attached to that name. -/
namespace ViveProofs.CoreSyntax.StorageOp
open Vive.Frontend (declarations)

private theorem named (h : Physical.Nominal.Read scope raw out) (plain : out.cases = []) (mem : f ∈ out.fields) : Header.Name f.name := by
  cases h with
  | interface _ v => obtain ⟨_,_,_,_,_,rfl⟩ := v; cases mem
  | data _ _ _ layout =>
    cases layout with
    | variant _ arms => exact (arms.nonempty (List.map_eq_nil_iff.mp plain)).elim
    | product _ items _ =>
      obtain ⟨_,_,slot,⟨decl,_,_⟩,eq,_⟩ := items.origin mem
      rw [←eq]
      obtain ⟨_,_,_,_,_,_,_,_,name,_,_,rfl⟩ := decl
      exact name.1

theorem fields (h : declarations ms = .ok out) : FieldsNamed out.program.records := by
  obtain ⟨_,scope⟩ := Physical.Nominal.collection h
  intro r m plain f value
  obtain ⟨_,_,_,_,_,_,read⟩ := scope.member_iff.mp m
  exact named read plain value

end ViveProofs.CoreSyntax.StorageOp
