-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Selectors

/-! A line's eligible roles are ordered. A recovery or conditional
    assignment takes precedence over an inline exit. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout.Line

def Prefer (p : α → Prop) (take_ : α → Prop) (otherwise : Prop) :=
  (∃ i, p i ∧ take_ i) ∨ (¬∃ i, p i) ∧ otherwise

def Role (ts : Array Token) (deep opens : Bool) (f : Form) :=
  Prefer (Recovery ts opens) (fun i => .handler i = f) <|
  Prefer (Assignment ts) (fun i => .assignment i = f) <|
  Prefer (Transfer ts opens deep) (fun i => .transfer i = f) (.plain opens = f)

def Classified (ts : Array Token) (deep : Bool) (f : Form) :=
  ∃ opens : Bool, (opens = true ↔ Open ts deep) ∧ Role ts deep opens f

private theorem state (opens : Bool) : (opens = true ↔ Open ts deep) ↔ opens = pending ts deep := by
  rw [←pending_iff]
  cases opens <;> cases pending ts deep <;> simp

theorem classify_iff : classify ts deep = f ↔ Classified ts deep f := by
  simp only [Classified,state,exists_eq_left,Role,Prefer,←recovery_iff,←assignment_iff,←transfer_iff]
  unfold classify
  simp only [Id.run,pure,beq_iff_eq]
  generalize pending ts deep = opening
  cases recovery ts opening <;> simp
  cases assignment ts <;> simp
  cases transfer ts opening deep <;> simp

theorem Classified.unique (a : Classified ts deep f) (b : Classified ts deep g) : f = g :=
  (classify_iff.mpr a).symm.trans (classify_iff.mpr b)

def Bounded (ts : Array Token) : Form → Prop
  | .handler i | .assignment i => i+1 < ts.size
  | .transfer i => i < ts.size
  | .plain _ => True

theorem Classified.bounded (h : Classified ts deep f) : Bounded ts f := by
  obtain ⟨opens,_,role⟩ := h
  rcases role with ⟨i,found,rfl⟩ | ⟨_,role⟩
  · exact found.2.2.index
  rcases role with ⟨i,found,rfl⟩ | ⟨_,role⟩
  · exact found.2.1.index
  rcases role with ⟨i,found,rfl⟩ | ⟨_,role⟩
  · exact found.2.2.2.1
  · rw [←role]; trivial

end ViveProofs.Parser.Layout.Emission
