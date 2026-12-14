-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Selection

/-! A lexical member is private to its defining file unless exposed. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame hidden)
open Vive.FrameCalls (Proc Slot)
open Vive.SourceSlots (Field)

def Encapsulated (fs : List Frame) (caller : Proc) (slot : Slot) (brand : String) :=
  (∃ i, slot.brand = some (brand,i)) ∧ ∃ f ∈ fs, f.name = brand ∧ f.origin ≠ caller.origin ∧ slot.name ∉ f.exposed

theorem hidden_iff (schemas : Collection ms fs) : hidden fs caller slot = some brand ↔ Encapsulated fs caller slot brand := by
  unfold hidden
  constructor
  · intro h
    cases bound : slot.brand with
    | none => simp [bound] at h
    | some p =>
      obtain ⟨marked,i⟩ := p
      cases search : fs.find? (·.name == marked) with
      | none => simp [bound,search] at h
      | some f =>
        obtain ⟨mem,e⟩ := (find_frame schemas).mp search
        simp [bound,search,guard] at h
        split at h
        · rename_i blocked
          cases h
          exact ⟨⟨i,bound⟩,_,mem,e,blocked⟩
        · cases h
  · rintro ⟨⟨i,bound⟩,f,mem,n,diff,no⟩
    have search := (find_frame schemas).mpr ⟨mem,n⟩
    simp [bound,search,guard,diff,no]

def slotAt (f : Frame) (i : Nat) (field : Field) : Slot := ⟨field.name,some (f.name,i)⟩

def Allowed (caller : Proc) (f : Frame) (field : Field) := f.origin = caller.origin ∨ field.name ∈ f.exposed

theorem brand (schemas : Collection ms fs) (frame : f ∈ fs) :
    hidden fs caller (slotAt f i field) = none ↔ Allowed caller f field := by
  have found := (find_frame schemas).mpr ⟨frame,rfl⟩
  by_cases e : f.origin = caller.origin <;> by_cases show_ : field.name ∈ f.exposed <;>
    simp [slotAt,hidden,found,guard,e,show_,Allowed]

end ViveProofs.CoreSyntax.Schemas
