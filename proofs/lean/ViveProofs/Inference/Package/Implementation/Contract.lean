-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Contracts
import ViveProofs.Inference.Discovery.Views
import ViveProofs.Surface.Rewrite.Arrays

/-! The logical and physical function types agree by position.
    Each corresponding parameter has the same nominal type and
    access mode. The implementation supplies the declared result. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Vive.Surface.Package
open ViveProofs.Surface.Rewrite (Paired)

structure SameTypes (declared physical : FunctionType) : Prop where
  inputs : Paired (fun x y => x.2 = y.2) declared.params physical.params
  modes : physical.modes = declared.modes
  result : physical.result = declared.result

private theorem inputs_iff (xs ys : Array (String × Ty)) : ys.isEqv xs (fun a b => a.2 == b.2) ↔
    Paired (fun a b => a.2 = b.2) xs ys := by
  rw [Array.isEqv_iff_rel]
  exact ⟨fun ⟨n,each⟩ => ⟨n.symm,fun i _ b => (eq_of_beq (each i b)).symm⟩,
    fun h => ⟨h.1.symm,fun i b => beq_iff_eq.mpr (h.2 i (h.1.symm ▸ b) b).symm⟩⟩

private theorem refused (path site code msg) (k : Unit → Except String α) :
    (failAt path site code msg >>= k) = failAt path site code msg := rfl

private theorem denied (p : Prop) [Decidable p] (x : Except String α) (path site code msg) :
    (if p then failAt path site code msg else x) = .ok v ↔ ¬p ∧ x = .ok v := by split <;> simp_all [failAt]

private theorem required (p : Prop) [Decidable p] (x : Except String α) (path site code msg) :
    (if p then x else failAt path site code msg) = .ok v ↔ p ∧ x = .ok v := by split <;> simp_all [failAt]

theorem check_types_iff : checkTypes path name declared physical = .ok () ↔ SameTypes declared physical := by
  simp only [checkTypes,pure_bind,refused,denied,required,bne_iff_ne,Classical.not_not,inputs_iff]
  exact ⟨fun ⟨_,modes,inputs,res,_⟩ => ⟨inputs,modes,res⟩,fun h => ⟨h.inputs.1.symm,h.modes,h.inputs,h.result,rfl⟩⟩

theorem SameTypes.atPosition {i : Nat} (h : SameTypes declared physical) (src : declared.params[i]? = some (n,ty)) :
    ∃ name, physical.params[i]? = some (name,ty) := by
  obtain ⟨⟨name,t⟩,hit,eq⟩ := h.inputs.index src
  change ty = t at eq
  exact ⟨name,eq.symm ▸ hit⟩

theorem SameTypes.types (h : SameTypes declared physical) :
    physical.params.map Prod.snd = declared.params.map Prod.snd := by
  apply Array.ext (by simp [h.inputs.1])
  intro i l r
  rw [Array.getElem_map,Array.getElem_map]
  exact (h.inputs.2 i _ _).symm

end ViveProofs.Inference.Package.Implementation
