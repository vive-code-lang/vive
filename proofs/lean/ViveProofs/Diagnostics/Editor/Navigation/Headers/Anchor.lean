-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Alignment
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Parts

/-! An authored proc keyword identifies its own occurrence in the editor row and preserves the exact following tokens. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token lex)
open Parser.Operands (render)

private def ok (kw t : Token) := t.column >= kw.column && t.text != "pub" && t.text != "private"

theorem Alignment.start (h : Alignment d pre kw tail_) (cmd : ProcedureKeyword kw) :
    Start d kw.line kw.column (onLine pre kw.line).length := by
  have shape : d.row kw.line = (onLine pre kw.line ++ kw :: onLine tail_ kw.line).toArray := by
    simpa using congrArg List.toArray h.bucket
  have passed : (onLine pre kw.line).findIdx? (ok kw) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro t mem
    have lower := h.lower _ mem
    simp [ok,show ¬ kw.column ≤ t.column by omega]
  have yes : ok kw kw := by rcases cmd with q | q <;> simp [ok,q]
  refine ⟨?_,kw,?_,cmd⟩
  · change (d.row kw.line).findIdx? (ok kw) = _
    rw [shape,List.findIdx?_toArray,List.findIdx?_append,passed]
    simp [yes]
  · rw [shape]
    simp

/-- The keyword can occur anywhere in a source file, including after
    another declaration on the same row. Actual lexing determines
    its precise row index and the following normalized parts. -/
theorem lexed (ok_ : lex path text 1 = .ok ts) (split_ : real ts.toList = pre ++ kw :: tail_)
    (proc : ProcedureKeyword kw) (word : Word tail_ ident site) :
    After (Document.parse path text) ident kw.line kw.column site := by
  have cursor := aligned ok_ split_
  exact ⟨_,cursor.start proc,by rw [cursor.future];exact word⟩

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
