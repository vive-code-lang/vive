-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Slots
import ViveProofs.Parser.Headers.Parameters

/-! An indented physical header uses the ordinary input modes.
    Custody is determined by the exit masks or frame states. -/
namespace ViveProofs.Parser.Frames
open Vive.Source (Field)
open Vive.Surface (Cursor)
open Vive.Surface.Frame (PlaceTypes EntryRow formalFields inputFields sharedSlot readFormals)
open Vive.Surface.Frame.Logical (Parameter)

def Formal (s : Cursor) (fields : List Field) (t : Cursor) :=
  ∃ role u, Headers.mode .inputs s role u ∧ role ≠ "take" ∧
    Slots (Headers.slotRole role (role == "view")) u fields t

theorem formal_iff : Reads formalFields s xs t ↔ Formal s xs t := by
  simp [formalFields,Headers.mode_iff,slots_iff,reads_ite,Formal,Vive.Surface.Frame.Logical.slotMode,
    Headers.slotRole,and_assoc,exists_and_left]

theorem Formal.read (h : Formal s xs t) : Reads formalFields s xs t :=
  formal_iff.mpr h

theorem Formal.span (h : Formal s xs t) : Span s t := by
  obtain ⟨_,_,mark,_,fields⟩ := h
  exact mark.span.trans fields.span

theorem Formal.live (h : Formal s xs t) (start : Live s) : Live t := by
  obtain ⟨_,_,mark,_,fields⟩ := h
  apply fields.live
  rcases mark with ⟨key,_,_,rfl⟩ | ⟨_,_,rfl⟩
  · apply start.take
    intro e
    simp [Headers.hasMode,e] at key
  · exact start

def publishedSlot (p : Parameter) :=
  CoreSyntax.Header.typed p.name p.ty (p.mode == "out") (Headers.slotRole p.mode p.mode.isEmpty)

def InputFields (d : PlaceTypes) (s : Cursor) (part : EntryRow) (t : Cursor) :=
  (token s).text ≠ "<inputs>" ∧
  (if (token s).text = "<captured>" then
    ∃ ps, Headers.Captured d s ps t ∧ (∀ p ∈ ps, p.inputPath = []) ∧ (ps.map publishedSlot,ps) = part
   else ∃ xs, Formal s xs t ∧ (xs,[]) = part)

theorem inputFields_iff : Reads (inputFields d) s part t ↔ InputFields d s part t := by
  have one : sharedSlot = publishedSlot := rfl
  by_cases merge : (token s).text = "<captured>" <;>
    simp [inputFields,reads_ite,formal_iff,Headers.captured_iff,InputFields,merge,one,and_assoc,exists_and_left]
  simp only [←and_assoc,exists_eq_right]

theorem InputFields.span (h : InputFields d s part t) : Span s t := by
  obtain ⟨_,items⟩ := h
  split at items
  · obtain ⟨_,⟨_,_,_,rfl⟩,_⟩ := items
    exact Span.advance.trans .advance
  · obtain ⟨_,raw,_⟩ := items
    exact raw.span

def Formals (d : PlaceTypes) (s : Cursor) (row : EntryRow) (t : Cursor) :=
  ∃ chunks, Parens (InputFields d) s chunks t ∧
    let roles := chunks.flatMap Prod.snd
    (∀ p ∈ roles, p.mode ≠ "take") ∧ (chunks.flatMap Prod.fst,roles.filter (·.mode != "out")) = row

theorem formals_iff : Reads (readFormals d) s row t ↔ Formals d s row t := by
  have group : Reads (inputFields d) = InputFields d := by
    funext s row t; exact propext inputFields_iff
  simp [readFormals,Formals,-List.any_flatMap,-List.mem_flatMap,reads_ite,parens_iff,group,and_assoc,exists_and_left]
  simp only [←and_assoc,exists_eq_right]
  exact ⟨fun ⟨xs,h⟩ => ⟨xs.toList,h⟩, fun ⟨xs,h⟩ => ⟨xs.toArray,h⟩⟩

theorem Formals.read (h : Formals d s row t) : Reads (readFormals d) s row t := formals_iff.mpr h

theorem Formals.span (h : Formals d s row t) : Span s t := by
  obtain ⟨_,items,_⟩ := h
  exact items.span fun item => item.span

theorem Formals.live (h : Formals d s row t) (term : Declarations.Terminated s.tokens) : Live t := by
  obtain ⟨_,items,_⟩ := h
  cases items with
  | empty op cl => exact ((term.at (by simp [op])).take (by simp [op])).take (by simp [cl])
  | items op ne seq cl =>
    have tokens := (Span.advance.trans (seq.span fun item => item.span)).tokens
    rw [←tokens] at term
    exact (term.at (by simp [cl])).take (by simp [cl])

def InputModes (xs : List Parameter) := ∀ x ∈ xs, x.mode ≠ "out" ∧ x.mode ≠ "take"

theorem Formals.input_modes (h : Formals d s row t) : InputModes row.2 := by
  obtain ⟨_,_,keep,rfl⟩ := h
  intro p mem
  obtain ⟨here,live⟩ := List.mem_filter.mp mem
  exact ⟨bne_iff_ne.mp live,keep p here⟩

end ViveProofs.Parser.Frames
