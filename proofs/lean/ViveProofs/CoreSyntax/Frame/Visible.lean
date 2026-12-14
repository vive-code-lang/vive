-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Selection

/-! Visibility of physical frame slots. A hidden name occupies the
    same position with an empty public spelling. A caller in another
    file can see a branded field only through a word exposure. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame hidden visible)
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

theorem visible_length (fs : List Frame) (caller : Proc) : (caller.slots.map (visible fs caller)).length = caller.slots.length := by
  simp [visible]

def output (fs : List Frame) (caller : Proc) (slot : Slot) :=
  if (hidden fs caller slot).isSome then "" else slot.name

theorem visible_at {j : Nat} (hit : (caller : Proc).slots[j]? = some slot) :
    (caller.slots.map (visible fs caller))[j]? = some (output fs caller slot) := by simp [visible,hit,output]

theorem identifier_nonempty (valid : Header.Name n) : n ≠ "" := by
  obtain ⟨a,cs,eq,_⟩ := valid.first
  rintro rfl
  cases eq

theorem spelled (schemas : Collection ms fs) (frame : f ∈ fs) (field_ : f.fields[i]? = some field) :
    output fs caller (slotAt f i field) = field.name ↔ Allowed caller f field := by
  have ne := identifier_nonempty ((schemas.ready frame).fields _ (List.mem_of_getElem? field_))
  rw [←brand schemas frame (i := i)]
  unfold output
  cases hidden fs caller (slotAt f i field) <;> simp [slotAt,Ne.symm ne]

theorem visibility {j : Nat} (schemas : Collection ms fs) (frame : f ∈ fs) (field_ : f.fields[i]? = some field)
    (hit : (caller : Proc).slots[j]? = some (slotAt f i field)) :
    (caller.slots.map (visible fs caller))[j]? = some field.name ↔ Allowed caller f field := by
  rw [visible_at hit,Option.some.injEq,spelled schemas frame field_]

theorem foreign_word {j : Nat} (schemas : Collection ms fs) (frame : f ∈ fs) (field_ : f.fields[i]? = some field)
    (hit : (caller : Proc).slots[j]? = some (slotAt f i field)) (foreign : f.origin ≠ caller.origin)
    (exposed : (caller.slots.map (visible fs caller))[j]? = some field.name) : field.type = some "word" :=
  (schemas.ready frame).toProper.exposure (List.mem_of_getElem? field_) (((visibility schemas frame field_ hit).mp exposed).resolve_left foreign)

end ViveProofs.CoreSyntax.Schemas

