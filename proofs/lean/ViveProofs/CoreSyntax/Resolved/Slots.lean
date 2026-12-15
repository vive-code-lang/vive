-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Header.Fields
import ViveProofs.CoreSyntax.Resolved.Annotation
import ViveProofs.CoreSyntax.Types.Resolve

/-! A typed slot in a record or locals clause. The source supplies
    its name, optional vacancy, type, and optional borrow origins. -/
namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.Frontend.Header (slot slotType)
open CoreSyntax.Header (bind_iff)

def TypedSlot (scope : TypeScope) (params : List String) (loc token : String) (result : Slot) :=
  ∃ head spec name vacant spelling origins ty, Text.Delimited ':' token.toList [head,spec] ∧
    Header.SlotName head name vacant ∧ Annotation spec spelling origins ∧ Types.Denotes scope params spelling ty ∧
    result = {name,ty,live := !vacant,origins,location := some loc}

theorem slot_iff (scope : TypeScope) : slot scope.resolve params loc token = .ok out ↔ TypedSlot scope params loc token out := by
  constructor
  · intro h
    unfold slot at h
    split at h
    · rename_i head spec split_
      simp only [slotType,bind_iff,pure,Except.pure,Except.ok.injEq] at h
      obtain ⟨⟨n,v⟩,name,⟨t,o⟩,origins,ty,type_,eq⟩ := h
      exact ⟨head,spec,n,v,t,o,ty,Header.slotField_iff.mp split_,Header.storageSlotName_iff.mp name,
        annotation_iff.mp origins,(Types.resolve_iff _).mp type_,eq.symm⟩
    · contradiction
  · rintro ⟨head,spec,n,v,t,o,ty,split_,name,origins,type_,rfl⟩
    have parts := (Header.slotField_iff (kind := some spec)).mpr split_
    simp [slot,parts,Header.storageSlotName_iff.mpr name,slotType,annotation_iff.mpr origins,
      (Types.resolve_iff _).mpr type_,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Resolved
