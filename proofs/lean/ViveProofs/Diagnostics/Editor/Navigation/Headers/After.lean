-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Word

/-! The selected procedure word starts at the token immediately after its header keyword, even when both spellings agree. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)
open Vive.Surface.Frame (symbolText)

def leading (d : Document) (row col : Nat) :=
  (d.row row).findIdx? fun t => t.column >= col && t.text != "pub" && t.text != "private"

def ProcedureKeyword (kw : Token) := kw.text = "proc" ∨ kw.text = "fn"

def Start (d : Document) (row col i : Nat) :=
  leading d row col = some i ∧ ∃ kw, (d.row row)[i]? = some kw ∧ ProcedureKeyword kw

def After (d : Document) (ident : String) (row col : Nat) (site : Token × Token) :=
  ∃ i, Start d row col i ∧ Word (rest d (row-1) (i+1)) ident site

theorem after_iff {d : Document} : d.afterProc? ident row col = some site ↔ After d ident row col site := by
  simp [After,Start,leading,Document.afterProc?,guard,Option.bind_eq_some,span_iff,
    ProcedureKeyword,Decidable.or_iff_not_imp_left,and_assoc]
  constructor
  · rintro ⟨i,pos,kw,at_,cmd,word⟩; exact ⟨i,pos,⟨kw,at_,cmd⟩,word⟩
  · rintro ⟨i,pos,⟨kw,at_,cmd⟩,word⟩; exact ⟨i,pos,kw,at_,cmd,word⟩

theorem selected {d : Document} (h : After d ident row col site) : d.findProcedure ident row col = some site := by
  rw [Document.findProcedure,after_iff.mpr h]
  rfl

theorem simple {d : Document} (begin_ : Start d row col i) (first_ : rest d (row-1) (i+1) = t::xs) :
    d.findProcedure (symbolText t) row col = some (t,t) := by
  exact selected ⟨i,begin_,by rw [first_];exact .end_ _⟩

theorem field {d : Document} : d.findProcedure ident row col = some site ↔
    After d ident row col site ∨ ((∀ q, ¬After d ident row col q) ∧ ∃ t, d.findName ident row col = some t ∧ (t,t) = site) := by
  unfold Document.findProcedure
  simp only [←after_iff]
  cases d.afterProc? ident row col <;> simp

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
