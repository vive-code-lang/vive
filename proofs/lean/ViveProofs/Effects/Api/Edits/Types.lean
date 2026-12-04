-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Values
import ViveProofs.Effects.Api.Edits.Shapes

/-! Type information used by the selected API survives the
    construction of callable signatures and expression positions. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Environment.Declarations (erase)

private theorem residents (e : TypeEnv) (t) : (erase e).hasResident t = e.hasResident t := by
  induction t <;> simp [TypeEnv.hasResident, *]
  rfl

private theorem owners (e : TypeEnv) (t) : (erase e).ownerCount t = e.ownerCount t := by
  induction t <;> simp [TypeEnv.ownerCount, *]
  rfl

private theorem suggested (e : TypeEnv) (t) : Ownership.suggestedCoreType (erase e) t = Ownership.suggestedCoreType e t := by
  induction t <;> simp [Ownership.suggestedCoreType,owners, *]
  rfl

theorem owner_eq (e : TypeEnv) (t) : Driver.hasOwner (erase e) t = Driver.hasOwner e t := by
  unfold Driver.hasOwner Ownership.coreType?
  rw [residents,suggested]
  rfl

theorem shapes (source : erase a = erase b) : Shapes a b := by
  have same : Shapes (erase a) (erase b) := by rw [source]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨same.domains,same.records,same.variants,same.layouts,same.resources,?_⟩
  funext ty
  rw [←owner_eq a,←owner_eq b,source]

end ViveProofs.Effects.Api.Edits
