-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Parts
import ViveProofs.Parser.Frames.Procedure

/-! Every successful braced header carries consecutive real name tokens after its proc keyword, with the compiler’s normalized name. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token Cursor)
open Vive.Surface.Frame (symbolText)
open Parser (token)
open Parser.Operands (input render)
open Parser.Frames (Live)

private theorem open_ (live : Live s) : input s = token s :: input (Parser.advance s) := by
  cases eq : input s with
  | nil => obtain ⟨_,mem,_⟩ := live;rw [eq] at mem;cases mem
  | cons x xs => rw [Parser.Operands.head eq,Parser.Operands.input_advance,eq];rfl

def Pieces (tokens : List Token) (ident : String) :=
  ∃ parts tail_, tokens = parts ++ tail_ ∧ parts ≠ [] ∧ (∀ t ∈ parts, t.text ≠ "<eof>") ∧ render parts = ident

theorem written (h : Parser.Operands.Word marks s ident t) : Pieces (input s) ident := by
  obtain ⟨parts,_,_,src,⟨nonempty,steps,_⟩,head,_⟩ := h
  exact ⟨parts,_,src,nonempty,steps.no_eof,head⟩

private theorem hint {v : Token} (txt : v.text = "cold") : symbolText v = "cold" := by
  apply String.ext
  change (symbolText v).toList = _
  rw [Parser.Operands.symbol_eq]
  unfold Parser.Operands.spelling
  rw [txt]
  rfl

theorem name_parts (h : Parser.Frames.Name s ident place t) (live : Live s) : Pieces (input s) ident := by
  obtain ⟨_,read,_⟩ := h
  cases read with
  | ordinary _ h => exact written h
  | cold kw _ =>
    refine ⟨[token s],_,open_ live,by simp,by simp [kw],?_⟩
    rw [render_one,hint kw]
  | generic kw _ word =>
    obtain ⟨ps,xs,src,_,clean,eq⟩ := written word
    refine ⟨token s :: ps,xs,?_,by simp,?_,?_⟩
    · rw [open_ live,src];rfl
    · intro v mem
      rcases List.mem_cons.mp mem with rfl|member
      · simp [kw]
      · exact clean _ member
    · rw [render_cons,hint kw,eq]

structure Opening (s : Cursor) (ident : String) (line col : Nat) : Prop where
  proc : (token s).text = "proc"
  line_ : (token s).line = line
  column : (token s).column = col
  parsed : Pieces (input (Parser.advance s)) ident

theorem opening (h : Parser.Frames.Procedure file s decl t) (live : Live s) :
    Opening s decl.procedure.name decl.header.number decl.header.column := by
  cases h with
  | parsed cmd name_ => exact ⟨cmd,rfl,rfl,name_parts name_ (live.take (by simp [cmd]))⟩

theorem opened (live : Live s) : s.tokens.toList = s.tokens.toList.take s.pos ++ token s :: input (Parser.advance s) := by
  rw [←open_ live]
  exact (List.take_append_drop ..).symm

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
