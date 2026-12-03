-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Declaration

/-! A physical frame callable from the value reader has only slots:
    live inputs followed by one vacant word result. The typed spellings
    of its exits either use the inheritance shorthand or cover the
    expected success and refusal fields. -/
namespace ViveProofs.Parser.Frames
open Vive.Source (Signature Field)
open Vive.Surface.Frame (isValueFrame)
open Std (HashSet)

abbrev Slot := Vive.Source.Formal

def Inherits (frame : Signature) (out : Slot) :=
  frame.ok.inheritEntry ∧ frame.ok.fields = [out.name] ∧ frame.err.inheritEntry ∧ frame.err.fields = []

def Includes (actual required : List String) :=
  (HashSet.ofList actual).size = required.length ∧ ∀ word ∈ required, word ∈ actual

def ExitFrame (frame : Signature) (out : Slot) :=
  let inputs := frame.entry.dropLast.map Field.entryToken
  Inherits frame out ∨ Includes (frame.exitFields frame.ok) ((out.name ++ ":word") :: inputs) ∧
    Includes (frame.exitFields frame.err) inputs

def ValueFrame (frame : Signature) (inputs : List Slot) (out : Slot) :=
  frame.entry = (inputs ++ [out]).map Field.slot ∧ out.live = false ∧ out.type = some "word" ∧
    (∀ f ∈ inputs, f.live) ∧ ExitFrame frame out

private theorem tests (p q : Prop) [Decidable p] [Decidable q] (b : Bool) :
    (if p then if q then true else b else false) = true ↔ p ∧ (q ∨ b) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

private theorem shape : isValueFrame frame args ↔ ∃ out,
    args.getLast? = some out ∧ out.live = false ∧ out.type = some "word" ∧ args.length = frame.entry.length ∧
      (∀ f ∈ args.dropLast, f.live) ∧ ExitFrame frame out := by
  cases h : args.getLast? with
  | none => simp [isValueFrame,Id.run,h]
  | some out =>
    simp [isValueFrame,Id.run,h,ExitFrame,Inherits,Includes,HashSet.contains_ofList,and_assoc]
    rw [tests]
    simp [HashSet.contains_ofList,and_assoc]

private def slots (fields : List Field) := fields.filterMap fun
  | .slot f => some f
  | _ => none

private theorem slot_length (fields : List Field) : (slots fields).length ≤ fields.length := List.length_filterMap_le _ _

private theorem slot_list (equal : (slots fields).length = fields.length) : fields = (slots fields).map Field.slot := by
  induction fields with
  | nil => rfl
  | cons x xs ih =>
    have len := slot_length xs
    cases x with
    | slot f =>
      change (f :: slots xs).length = xs.length+1 at equal
      exact congrArg (Field.slot f :: ·) (ih (by simpa using equal))
    | group _ | capability _ =>
      change (slots xs).length = xs.length+1 at equal
      omega

private theorem slotted (args : List Slot) : slots (args.map Field.slot) = args := by
  induction args with
  | nil => rfl
  | cons f fs ih => exact congrArg (f :: ·) ih

theorem ValueFrame.args (h : ValueFrame frame inputs out) : frame.formals = inputs ++ [out] := by
  change slots frame.entry = _
  rw [h.1,slotted]

theorem isValueFrame_iff : isValueFrame frame frame.formals ↔ ∃ inputs out, ValueFrame frame inputs out := by
  rw [shape]
  constructor
  · rintro ⟨out,last,empty,word,len,live,exit_⟩
    have order : frame.formals.dropLast ++ [out] = frame.formals := by
      simpa [List.dropLast_eq_take,last] using List.take_append_getLast? frame.formals
    exact ⟨_,out,by rw [order]; exact slot_list len,empty,word,live,exit_⟩
  · rintro ⟨inputs,out,h⟩
    rw [h.args]
    obtain ⟨eq,empty,word,live,exit_⟩ := h
    exact ⟨out,by simp,empty,word,by simp [eq],by simpa using live,exit_⟩

end ViveProofs.Parser.Frames
