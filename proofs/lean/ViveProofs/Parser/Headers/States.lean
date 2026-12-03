-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Parameters
import ViveProofs.Parser.Declarations.Lists

/-! References to a branded frame group and its optional state. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor)
open Vive.Surface.Frame.Logical (frameState frameStates)
open Declarations (Separated commaList_iff)

inductive State (s : Cursor) : String → Cursor → Prop
  | group (pct : (token s).text = "%") (group : Symbol (advance s) name t) (plain : (token t).text ≠ ".") :
      State s ("%" ++ name) t
  | named (pct : (token s).text = "%") (group : Symbol (advance s) name u)
      (dot : (token u).text = ".") (state : Symbol (advance u) value t) :
      State s ("%" ++ name ++ ("." ++ value)) t

theorem state_iff : Reads frameState s name t ↔ State s name t := by
  simp [frameState,symbol_iff,accept_bind,and_assoc,exists_and_left]
  constructor
  · rintro ⟨pct,_,_,name,(⟨plain,rfl,rfl⟩ | ⟨dot,_,state,rfl⟩)⟩
    · exact .group pct name plain
    · simpa using State.named pct name dot state
  · intro h
    cases h with
    | group pct name plain => exact ⟨pct,_,_,name,.inl ⟨plain,rfl,rfl⟩⟩
    | named pct name dot state => exact ⟨pct,_,_,name,.inr ⟨dot,_,state,rfl⟩⟩

theorem State.span (h : State s x t) : Span s t := by
  cases h with
  | group _ name => exact Span.advance.trans name.span
  | named _ name _ state => exact ((Span.advance.trans name.span).trans .advance).trans state.span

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
