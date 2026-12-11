-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames
import Vive.Core.ValueInputs

/-! The visible names and types of word operands, including private
    working slots and substitution of type parameters. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check ValueInputs

def bindSlot (s : Slot) := (s.name,s.ty)

def bindings (slots : List Slot) := slots.map bindSlot

def WordSlot (slots : List Slot) (n : String) := (n,Ty.word) ∈ bindings slots

def Visible (d : Proc) := WordSlot (ValueInputs.bodyScope d).slots

instance : Decidable (WordSlot slots s) := by unfold WordSlot; infer_instance

theorem WordSlot.member (hit : WordSlot slots n) : ∃ s ∈ slots, s.name = n ∧ s.ty = .word := by
  obtain ⟨s,where_,eq⟩ := List.mem_map.mp hit
  exact ⟨s,where_,Prod.mk.inj eq⟩

theorem WordSlot.mk (mem : s ∈ slots) (nm : s.name = n) (ty : s.ty = .word) : WordSlot slots n :=
  List.mem_map.mpr ⟨s,mem,by simp [bindSlot,nm,ty]⟩

theorem WordSlot.named (hit : WordSlot slots n) : slots.any (·.name == n) := by
  obtain ⟨s,mem,eq,_⟩ := hit.member
  exact List.any_eq_true.mpr ⟨s,mem,by simp [eq]⟩

variable {d : Proc} {i : Nat}

def public_ (v s : List String) (x : Slot) := (formalName v s x.name,x.ty)
def private_ (v s : List String) (x : Slot) := ((workingName? v s x.name).getD x.name,x.ty)

def layout (d : Proc) := d.args.map (public_ d.valueInputs d.stagedResults) ++ d.locals.map (private_ d.valueInputs d.stagedResults)

private theorem renamed (x : Slot) (n : Option String) :
    bindSlot (match n with | some v => {x with name := v} | none => x) = (n.getD x.name,x.ty) := by cases n <;> rfl

theorem bindings_layout (d : Proc) : bindings (bodyScope d).slots = layout d := by
  unfold layout bindings bodyScope
  split
  · rename_i plain
    simp only [Bool.and_eq_true,List.isEmpty_iff] at plain
    simp [plain.1,plain.2,Proc.slots,Id.run,pure]
    rfl
  simp only [Id.run,pure,bind,pure_bind,Id.instMonad,Proc.slots,List.map_append,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro _ _
  exact renamed _ _

theorem visible_iff : Visible d name ↔ (name,Ty.word) ∈ layout d := by unfold Visible WordSlot; rw [bindings_layout]

def mapped (bs : List (String × Ty)) (s : String × Ty) := (s.1,s.2.subst bs)

def SpecializedWord (d : Proc) (bs : List (String × Ty)) (name : String) := (name,Ty.word) ∈ (layout d).map (mapped bs)

theorem Visible.specialized (h : Visible d n) : SpecializedWord d bs n := by
  have x := List.mem_map_of_mem (f:=mapped bs) (visible_iff.mp h)
  simpa [mapped,Ty.subst,SpecializedWord] using x

private theorem at_slot (i : Nat) (inside : i < d.slots.length) : bindSlot (slotAt d i) ∈ bindings d.slots := by
  rw [←indexedSlot]
  have h : i < d.slots.toArray.size := by simpa using inside
  rw [getElem!_pos d.slots.toArray i h,List.getElem_toArray]
  exact List.mem_map_of_mem (List.getElem_mem inside)

theorem width (d : Proc) : (bodyScope d).slots.length = d.slots.length := by
  unfold bodyScope
  split <;> simp [Proc.slots,Id.run,pure]

theorem ordered (ok : i < d.slots.length) (ty : (slotAt (bodyScope d) i).ty.subst bs = .word) :
    SpecializedWord d bs (slotAt (bodyScope d) i).name := by
  have e := List.mem_map_of_mem (f:=mapped bs) (at_slot (d:=bodyScope d) i (by rw [width]; exact ok))
  simpa [SpecializedWord,bindings_layout,mapped,bindSlot,ty] using e

theorem SpecializedWord.cloned (h : SpecializedWord d bs n) (layout_ : (layout d).map (mapped bs) <+: layout target) :
    Visible target n := visible_iff.mpr (layout_.subset h)

end ViveProofs.Execution.Specialization
