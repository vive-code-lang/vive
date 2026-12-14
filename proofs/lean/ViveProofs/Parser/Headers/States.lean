-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Parameters
import ViveProofs.Parser.Lists.Syntax

/-! References to a branded frame group and its optional state. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor)
open Vive.Surface.Frame.Logical (frameName frameState frameStates)

def State (s : Cursor) (name : String) (t : Cursor) :=
  (token s).text = "%" ∧ ∃ parts, MemberPath (advance s) parts t ∧
    ∃ id, frameName (advance s) (".".intercalate parts) = .ok id ∧ "%" ++ id = name

theorem state_iff : Reads frameState s name t ↔ State s name t := by
  simp [frameState,State,Frames.lift_iff,memberPath_iff,and_assoc,exists_and_left]
  intro _
  exact ⟨fun ⟨_,_,h,_,bind,rfl,eq⟩ => ⟨_,h,_,bind,eq⟩,fun ⟨_,h,_,bind,eq⟩ => ⟨_,_,h,_,bind,rfl,eq⟩⟩

theorem State.span (h : State s x t) : Span s t := by
  obtain ⟨_,_,⟨root,tail⟩,_⟩ := h
  exact Span.advance.trans (root.span.trans (tail.span (fun name => Span.advance.trans name.span)))

abbrev States := Separated State

theorem states_iff : Reads frameStates s names t ↔ States s names t := by
  simp [frameStates,commaList_iff]
  constructor
  · rintro ⟨_,read,rfl⟩
    exact read.map (fun _ _ _ => state_iff.mp)
  · intro h
    exact ⟨names.toArray,h.map (fun _ _ _ => state_iff.mpr),rfl⟩

theorem States.span (h : States s xs t) : Span s t := Separated.span h (fun x => x.span)

theorem States.nonempty (h : States s xs t) : xs ≠ [] := by cases h; simp

end ViveProofs.Parser.Headers
