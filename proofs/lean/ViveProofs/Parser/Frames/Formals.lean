-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Slots
import ViveProofs.CoreSyntax.Header.Typed

/-! A slot mode is contextual. A type, vacancy or separator keeps a
    place named val, read or edit from being interpreted as a mode. -/
namespace ViveProofs.Parser.Frames
open Vive.Source (SlotMode Field)
open Vive.Surface (Cursor)
open Vive.Surface.Frame (formalFields readFormals formalSlots formalMode?)

def Marked (s : Cursor) (mode : SlotMode) :=
  CoreSyntax.Header.Marker (token s).text mode ∧ (token s 1).text ∉ ["?",":",",",")"]

private def marker (s : Cursor) := formalMode? (token s).text (token s 1).text

private theorem some_iff : marker s = some mode ↔ Marked s mode := by
  unfold marker formalMode? Marked
  split <;> simp_all [CoreSyntax.Header.marker_iff]

private theorem none_iff : marker s = none ↔ ¬∃ mode, Marked s mode := by
  simp only [←some_iff]
  cases marker s <;> simp

inductive Formal (s : Cursor) : List Field → Cursor → Prop
  | plain (no : ¬∃ mode, Marked s mode) (slots : Slots .place s fs t) : Formal s fs t
  | marked (key : Marked s mode) (slots : Slots mode (advance s) fs t) : Formal s fs t

theorem Marked.live (h : Marked s mode) (live : Live s) : Live (advance s) := by
  apply live.take
  have key := h.1
  generalize e : (token s).text = w at key
  cases key <;> simp [e]

private theorem raw (lead : marker s = opt) :
    Reads formalFields s fs t ↔ Slots (opt.getD .place) (if opt.isSome then advance s else s) fs t := by
  unfold marker at lead
  cases opt <;> simp [formalFields,reads_ite,lead,slots_iff,and_assoc,exists_and_left]

theorem Formal.read (h : Formal s xs t) : Reads formalFields s xs t := by
  cases h with
  | plain no slots => exact (raw (none_iff.mpr no)).mpr slots
  | marked key slots => exact (raw (some_iff.mpr key)).mpr slots

theorem Formal.span (h : Formal s xs t) : Span s t := by
  cases h with
  | plain _ fields => exact fields.span
  | marked _ fields => exact Span.advance.trans fields.span

theorem formal_iff : Reads formalFields s xs t ↔ Formal s xs t := by
  refine ⟨?_,Formal.read⟩
  intro read
  cases m : marker s
  · exact .plain (none_iff.mp m) ((raw m).mp read)
  · exact .marked (some_iff.mp m) ((raw m).mp read)

theorem Formal.live (h : Formal s xs t) (start : Live s) : Live t := by
  cases h with
  | plain _ slots => exact slots.live start
  | marked key slots => exact slots.live (key.live start)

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
