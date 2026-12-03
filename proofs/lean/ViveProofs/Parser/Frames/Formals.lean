-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Declaration
import ViveProofs.Parser.Frames.Stream

/-! The by-value marker is contextual. A field named val is recorded
    as one word when a vacancy, type, or separator follows it. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor)
open Vive.Surface.Frame (formalWords readFormals parseWord)
open Declarations (Parens parens_iff)
open Operands (Word word_iff)

def Valued (s : Cursor) := (token s).text = "val" ∧ (token s 1).text ∉ ["?",":",",",")"]

inductive Formal (s : Cursor) : List String → Cursor → Prop
  | plain (no : ¬Valued s) (word : Word [",",")"] s name t) : Formal s [name] t
  | valued (mode : Valued s) (word : Word [",",")"] (advance s) name t) : Formal s ["val",name] t

theorem Valued.live (h : Valued s) (live : Live s) : Live (advance s) := live.take (by simp [h.1])

private theorem raw : Reads formalWords s xs t ↔
    (¬Valued s ∧ ∃ name, Reads (parseWord [",",")"]) s name t ∧ [name] = xs) ∨
    (Valued s ∧ ∃ name, Reads (parseWord [",",")"]) (advance s) name t ∧ ["val",name] = xs) := by
  simp [formalWords,reads_ite,Valued,and_assoc,exists_and_left,or_comm]

theorem Formal.read (h : Formal s xs t) : Reads formalWords s xs t := by
  cases h with
  | plain no w => exact raw.mpr (.inl ⟨no,_,w.reads,rfl⟩)
  | valued yes w => exact raw.mpr (.inr ⟨yes,_,w.reads,rfl⟩)

theorem Formal.span (h : Formal s xs t) : Span s t := by
  cases h with
  | plain _ w => exact (Operands.progress w.reads).1
  | valued _ w => exact Span.advance.trans (Operands.progress w.reads).1

theorem formal_transfer : Transfer (Reads formalWords) Formal := by
  intro s xs t live read
  rcases raw.mp read with ⟨no,n,w,rfl⟩ | ⟨yes,n,w,rfl⟩
  · have word := (word_iff live).mp w
    exact ⟨.plain no word,word.ended live⟩
  · have start := yes.live live
    have word := (word_iff start).mp w
    exact ⟨.valued yes word,word.ended start⟩

def Formals (s : Cursor) (words : List String) (t : Cursor) :=
  ∃ xs, Parens Formal s xs t ∧ xs.flatten = words

theorem Formals.read (h : Formals s args t) : Reads readFormals s args t := by
  obtain ⟨xs,params,rfl⟩ := h
  simp only [readFormals,reads_bind,reads_pure,parens_iff]
  exact ⟨xs.toArray,t,params.map (fun _ _ _ h => h.read),rfl,rfl⟩

theorem formals_transfer : Transfer (Reads readFormals) Formals := by
  intro s xs t live h
  simp only [readFormals,reads_bind,reads_pure,parens_iff] at h
  obtain ⟨_,u,read,rfl,rfl⟩ := h
  obtain ⟨args,tail⟩ := parens read live formal_transfer
  exact ⟨⟨_,args,rfl⟩,tail⟩

theorem formals_iff (live : Live s) : Reads readFormals s args t ↔ Formals s args t :=
  ⟨fun h => (formals_transfer live h).1,Formals.read⟩

theorem Formals.span (h : Formals s args t) : Span s t := by
  obtain ⟨_,ps,_⟩ := h
  exact ps.span (fun formal => formal.span)

theorem Formals.live (h : Formals s args t) (init : Live s) : Live t :=
  (formals_transfer init h.read).2

end ViveProofs.Parser.Frames
