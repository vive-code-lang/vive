-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Selection
import ViveProofs.Surface.Layout.Positions.Packing

/-! The fields of a word-level refinement fit the parent’s
    declared width. Variant fields begin strictly after the tag. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

open Representation (Certified)
open Positions (arm_at)

private theorem nominal {e : TypeEnv} (rec_ : e.isRecord ty = true) :
    ∃ n fs, ty = .named n ∧ e.records[n]? = some fs := by
  cases ty <;> simp [TypeEnv.isRecord,Std.HashMap.contains_eq_isSome_getElem?] at rec_
  exact ⟨_,_,rfl,Std.HashMap.getElem?_eq_some_getElem (h' := rec_)⟩

theorem unpacked {e : TypeEnv} (src : e.records[k]? = some fs) (bare : (Ownership.coreType? e (.named k)).isSome = false) :
    e.ownerCount (.named k) = 0 := by
  by_cases pos : 0 < e.ownerCount (.named k)
  · have found : (Ownership.suggestedCoreType e (.named k)).isSome := by
      simp [Ownership.suggestedCoreType,Std.HashMap.contains_eq_isSome_getElem?,src,pos]
      split <;>rfl
    unfold Ownership.coreType? at bare
    simp only [Ty.spelling,TypeEnv.hasResident,Std.HashMap.contains_eq_isSome_getElem?] at bare
    cases eq : e.residents[k]? <;> simp [eq] at bare
    cases a : e.privateCarriers[k]? <;> cases b : e.ownerTypes[k]? <;> simp [a,b] at bare
    rw [bare] at found
    cases found
  · omega

theorem field_size (mem : f ∈ fieldsAt e start fs) : f.width = e.width f.type := by
  obtain ⟨i,loc⟩ := Array.mem_iff_getElem?.mp mem
  rw [Positions.field_at] at loc
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp loc
  rfl

theorem product_fit (cert : Certified e) (which : form e t = .record fs) (mem : f ∈ fs) :
    f.offset + e.width f.type ≤ e.width t := by
  obtain ⟨plain,isRec,rfl⟩ := record_form which
  obtain ⟨k,src,rfl,hit⟩ := nominal isRec
  have bound := Positions.record_bounds cert hit (unpacked hit plain) mem
  rwa [field_size mem] at bound

theorem arm_field_fit (cert : Certified e) (which : form e t = .tagged as) (here : a ∈ as) (mem : f ∈ a.fields) :
    0 < f.offset ∧ f.offset + e.width f.type ≤ e.width t := by
  obtain ⟨_,_,sum,rfl⟩ := tagged_form which
  have bound := Positions.arm_fits cert sum here
  obtain ⟨i,loc⟩ := Array.mem_iff_getElem?.mp here
  rw [arm_at] at loc
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp loc
  obtain ⟨first,fit⟩ := Positions.branch_bounds mem
  rw [field_size mem] at fit
  exact ⟨first,Nat.le_trans fit bound⟩

end ViveProofs.Surface.Layout.Contracts
