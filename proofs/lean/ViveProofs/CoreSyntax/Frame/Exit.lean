-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.ExitGroup

/-! An individual exit token must be visible at its first matching
    formal. A group token carries the full brand, so the exit can
    describe private storage without exposing its member names. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame Use exitPart exitTokens hidden)
open Vive.FrameCalls (Proc Slot)
open Layouts (Segments)

def First (slots : List Slot) (name : String) (slot : Slot) := slot.name = name ∧
  ∃ pre post, slots = pre ++ slot :: post ∧ ∀ s ∈ pre, s.name ≠ name

theorem first_iff {slots : List Slot} : slots.find? (·.name == name) = some s ↔ First slots name s := by
  simp [First,List.find?_eq_some_iff_append]

def Admissible (frames : List Frame) (caller : Proc) (w : String) :=
  ∀ s, First caller.slots (fieldName w) s → ∀ n, ¬Encapsulated frames caller s n

theorem ordinary_exit (schemas : Collection ms fs) (off : ¬marked '%' w) :
    exitPart fs caller w render = .ok ts ↔ Admissible fs caller w ∧ ts = [w] := by
  have plain : ¬ w.startsWith "%" := fun h => off (marked_iff.mp h)
  have name_ : (w.splitOn ":").head! = fieldName w := Text.splitOn_head w ':'
  simp only [exitPart,Text.isPrefixOf_eq,plain,if_false,name_,Admissible,←first_iff,←hidden_iff schemas]
  cases caller.slots.find? (·.name == fieldName w) with
  | none => simp [pure,Except.pure,bind,Except.bind,eq_comm]
  | some s =>
    simp
    cases hidden fs caller s <;> simp [pure,Except.pure,bind,Except.bind,eq_comm]
    intro bad; cases bad

def ResultPart (frames : List Frame) (caller : Proc) (render : Use → List String) (w : String) (ts : List String) :=
  (∃ u, Chosen frames w u ∧ Contains caller u.frame ∧ ts = render u) ∨
  (¬marked '%' w ∧ Admissible frames caller w ∧ ts = [w])

theorem exit_part (schemas : Collection ms fs) : exitPart fs caller w render = .ok ts ↔ ResultPart fs caller render w ts := by
  by_cases h : marked '%' w
  · simp only [group_render schemas h,ResultPart,h,not_true_eq_false,false_and,or_false]
  · have no (u) : ¬Chosen fs w u := fun sel => h sel.marker
    simp [ordinary_exit schemas h,ResultPart,no,h]

theorem exit_iff (schemas : Collection ms fs) :
    exitTokens fs caller ws render = .ok ts ↔ Segments (ResultPart fs caller render) ws ts :=
  Segments.flatMapM_iff (fun _ _ => exit_part schemas)

theorem exit_contains (schemas : Collection ms fs) (words : exitTokens fs caller ws render = .ok ts)
    (member : w ∈ ws) (sel : Chosen fs w u) : Contains caller u.frame := by
  obtain ⟨_,parts,_⟩ := (exit_iff schemas).mp words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨other,alt,has,_⟩ | ⟨off,_⟩
  · have same := (resolve_iff schemas (marked_iff.mpr sel.marker)).mpr sel
    have eq := Except.ok.inj (same.symm.trans ((resolve_iff schemas (marked_iff.mpr sel.marker)).mpr alt))
    simpa [eq] using has
  · exact False.elim (off sel.marker)

theorem exit_public (schemas : Collection ms fs) (words : exitTokens fs caller ws render = .ok ts)
    (member : w ∈ ws) (off : ¬marked '%' w) (first : First caller.slots (fieldName w) slot) :
    ∀ n, ¬Encapsulated fs caller slot n := by
  obtain ⟨_,parts,_⟩ := (exit_iff schemas).mp words
  obtain ⟨_,_,part⟩ := parts.target member
  rcases part with ⟨u,sel,_⟩ | ⟨_,safe,_⟩
  · exact False.elim (off sel.marker)
  · exact safe slot first

end ViveProofs.CoreSyntax.Schemas

