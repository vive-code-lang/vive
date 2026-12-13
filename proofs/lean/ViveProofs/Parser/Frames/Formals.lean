-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Slots

/-! An indented physical header uses the ordinary input modes.
    Custody is determined by the exit masks or frame states. -/
namespace ViveProofs.Parser.Frames
open Vive.Source (Field)
open Vive.Surface (Cursor)
open Vive.Surface.Frame (formalFields readFormals)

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

def Formals (s : Cursor) (fields : List Field) (t : Cursor) :=
  ∃ xs, Parens Formal s xs t ∧ xs.flatten = fields

theorem Formals.read (h : Formals s args t) : Reads readFormals s args t := by
  obtain ⟨xs,params,rfl⟩ := h
  simp only [readFormals,reads_bind,reads_pure,parens_iff]
  exact ⟨xs.toArray,t,params.map (fun _ _ _ h => h.read),rfl,rfl⟩

theorem formals_iff : Reads readFormals s args t ↔ Formals s args t := by
  refine ⟨?_,Formals.read⟩
  simp only [readFormals,reads_bind,reads_pure,parens_iff]
  rintro ⟨_,_,items,rfl,rfl⟩
  exact ⟨_,items.map (fun _ _ _ h => formal_iff.mp h),rfl⟩

theorem Formals.span (h : Formals s args t) : Span s t := by
  obtain ⟨_,ps,_⟩ := h
  exact ps.span (fun formal => formal.span)

theorem Formals.live (h : Formals s args t) (init : Live s) : Live t := by
  obtain ⟨_,ps,_⟩ := h
  exact (parens ps init (fun live item => ⟨item,item.live live⟩)).2

end ViveProofs.Parser.Frames
