-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Keys

/-! A line's eligible roles are ordered. A recovery or conditional
    assignment takes precedence over an inline exit. A match arm
    then selects its byte-key or ordinary form. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout.Line

def Prefer (p : α → Prop) (take_ : α → Prop) (otherwise : Prop) :=
  (∃ i, p i ∧ take_ i) ∨ (¬∃ i, p i) ∧ otherwise

def Role (ts : Array Token) (deep opens : Bool) (f : Form) :=
  Prefer (Recovery ts opens) (fun i => .handler i = f) <|
  Prefer (Assignment ts) (fun i => .assignment i = f) <|
  Prefer (Transfer ts opens deep) (fun i => (if ts[i]!.text = "then" then .result else .transfer i) = f) <|
  Prefer (Arrow ts) (fun i =>
    Prefer (ByteMatch ts i) (fun keys => .alternatives i keys = f) (.arm i opens = f)) (.plain opens = f)

def Classified (ts : Array Token) (deep : Bool) (f : Form) :=
  ∃ opens : Bool, (opens = true ↔ Open ts deep) ∧ Role ts deep opens f

private theorem state (opens : Bool) : (opens = true ↔ Open ts deep) ↔ opens = pending ts deep (arrow ts) := by
  rw [←pending_iff]
  cases opens <;> cases pending ts deep (arrow ts) <;> simp

theorem classify_iff : classify ts deep = f ↔ Classified ts deep f := by
  simp only [Classified,state,exists_eq_left,Role,Prefer,←recovery_iff,←assignment_iff,←transfer_iff,
    ←arrow_iff,←bytes_iff]
  unfold classify
  simp only [Id.run,pure,beq_iff_eq]
  generalize pending ts deep (arrow ts) = opening
  cases recovery ts opening <;> simp
  cases assignment ts <;> simp
  cases transfer ts opening deep <;> simp
  cases arrow ts with
  | none => simp
  | some i => cases h : byteChoices ts i <;> simp [h]

theorem Classified.unique (a : Classified ts deep f) (b : Classified ts deep g) : f = g :=
  (classify_iff.mpr a).symm.trans (classify_iff.mpr b)

def Bounded (ts : Array Token) : Form → Prop
  | .handler i | .assignment i => i+1 < ts.size
  | .transfer i | .arm i true => i < ts.size
  | .alternatives i keys => ByteMatch ts i keys
  | .arm i false => i+1 < ts.size
  | .result | .plain _ => True

theorem Classified.bounded (h : Classified ts deep f) : Bounded ts f := by
  obtain ⟨opens,open_,role⟩ := h
  rcases role with ⟨i,found,rfl⟩ | ⟨_,role⟩
  · exact found.2.2.index
  rcases role with ⟨i,found,rfl⟩ | ⟨_,role⟩
  · exact found.2.1.index
  rcases role with ⟨i,found,rfl⟩ | ⟨_,role⟩
  · split
    · trivial
    · exact found.2.2.2.1
  rcases role with ⟨i,arrow,many⟩ | ⟨_,rfl⟩
  · rcases many with ⟨_,m,rfl⟩ | ⟨_,rfl⟩
    · exact m
    cases opens
    · change i+1 < ts.size
      have inside := arrow.index
      have other : i ≠ ts.size-1 := by
        intro e
        have bad := open_.mpr (.inr (.inl (e ▸ arrow)))
        cases bad
      omega
    · exact arrow.index
  · trivial

end ViveProofs.Parser.Layout.Emission
