-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Procedure
import ViveProofs.Parser.Declarations.Lists
import ViveProofs.Parser.Declarations.Sentinel

/-! The mixed lexer places one final marker after the input. Physical
    compound words, grouped arguments and parenthesized lists leave
    this marker in the unread suffix. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor Token Parse)
open Operands (Ended input Word Arguments Header Placement)
open Declarations (Terminated Commas Parens)

abbrev Live (s : Cursor) := Ended (input s)

theorem live_of_end (h : Terminated s.tokens) (inside : s.pos < s.tokens.size) : Live s := by
  let i := s.tokens.size-1
  have pos : i < s.tokens.size := by unfold i; omega
  refine ⟨s.tokens[i],?_,(h.index (Array.getElem?_eq_getElem pos)).mpr (by unfold i; omega)⟩
  apply List.mem_iff_getElem?.mpr
  refine ⟨i-s.pos,?_⟩
  simp [input,show s.pos+(i-s.pos)=i by unfold i; omega,pos]

theorem Live.inside (h : Live s) : s.pos < s.tokens.size := by
  obtain ⟨_,mem,_⟩ := h
  have len := List.length_pos_of_mem mem
  simp [input] at len
  omega

theorem Live.take (h : Live s) (ok : (token s).text ≠ "<eof>") : Live (advance s) := Ended.step h ok

abbrev Args := Arguments id (Word [",",")"]) .list

theorem Args.live (h : Args s xs t) (live : Live s) : Live t :=
  (h.transfer (inv := Live) live (fun _ => Live.take)
    (fun _ _ _ initial piece => And.intro piece (piece.ended initial))).2

theorem Args.reads (h : Args s xs t) : Reads Vive.Surface.Frame.parseArguments s xs t := by
  rw [Vive.Surface.Frame.parseArguments,Operands.operands_iff]
  exact h.map (fun _ _ _ w => w.reads)

theorem Args.span (h : Args s xs t) : Span s t := (Operands.arguments_progress h.reads).1

def Name (s : Cursor) (name : String) (cold : Bool) (t : Cursor) :=
  ∃ u, Header (Word ["cold","("]) s name u ∧ Placement u cold t

theorem Name.live (h : Name s n cold t) (live : Live s) : Live t := by
  obtain ⟨u,base,hint⟩ := h
  have last : Live u := by
    cases base with
    | cold kw => exact live.take (by simp [kw])
    | ordinary _ word => exact word.ended live
    | generic kw _ word => exact word.ended (live.take (by simp [kw]))
  rcases hint with ⟨kw,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact last.take (by simp [kw])
  · exact last

theorem Name.span (h : Name s n cold t) : Span s t := by
  obtain ⟨u,base,hint⟩ := h
  have first : Span s u := by
    cases base with
    | cold => exact .advance
    | ordinary _ word => exact (Operands.progress word.reads).1
    | generic _ _ word => exact Span.advance.trans (Operands.progress word.reads).1
  rcases hint with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact first.trans .advance
  · exact first

def Transfer {α : Type} (p r : Cursor → α → Cursor → Prop) :=
  ∀ {s x t}, Live s → p s x t → r s x t ∧ Live t

private theorem commas (h : Commas p s xs t) (live : Live s) (transfer : Transfer p r) :
    Commas r s xs t ∧ Live t := by
  induction h with
  | stop no => exact ⟨.stop no,live⟩
  | more op item _ ih =>
    obtain ⟨first,after⟩ := transfer (live.take (by simp [op])) item
    obtain ⟨tail,last⟩ := ih after
    exact ⟨.more op first tail,last⟩

theorem parens (h : Parens p s xs t) (live : Live s) (transfer : Transfer p r) :
    Parens r s xs t ∧ Live t := by
  cases h with
  | empty op cl => exact ⟨.empty op cl,(live.take (by simp [op])).take (by simp [cl])⟩
  | items op ne seq cl =>
    obtain ⟨head,rest⟩ := seq
    obtain ⟨first,after⟩ := transfer (live.take (by simp [op])) head
    obtain ⟨tail,done⟩ := commas rest after transfer
    exact ⟨.items op ne (.first first tail) cl,done.take (by simp [cl])⟩

end ViveProofs.Parser.Frames

namespace ViveProofs.Parser.Declarations

theorem Terminated.at (h : Terminated s.tokens) (word : (token s).text ≠ "<eof>") : Frames.Live s := by
  apply Frames.live_of_end h
  by_cases here : s.pos < s.tokens.size
  · exact here
  have past := Array.getElem?_eq_none (show s.tokens.size ≤ s.pos by omega)
  have last := h.back
  cases e : s.tokens.back? <;> simp [e] at last
  simp [token,past,Array.back!_eq_back?,e,last] at word

end ViveProofs.Parser.Declarations
