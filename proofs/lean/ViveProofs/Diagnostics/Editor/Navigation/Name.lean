-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Extract
import ViveProofs.Diagnostics.Editor.Position.Row

/-! A selected declared name starts on the requested source line and occupies an exact scalar slice. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

open ViveProofs.Text (Suffix width)
open Position (Spelling)
open Vive.Surface (Token)
open Grammar.Lexer (SingleLine)

def raw (d : Document) (t : Token) (key : String) :=
  let i : String.Pos := ⟨(d.map.atScalar t.line t.column).byte⟩
  d.map.source.extract i (i + key)

theorem candidate {d : Document} (h : d.findName key line col = some token) :
    ∃ t ∈ d.row line, col ≤ t.column ∧ key.startsWith t.text ∧ raw d t key = key ∧
      token = {t with text := key,width := key.length} := by
  obtain ⟨t,mem,ok⟩ := Array.exists_of_findSome?_eq_some h
  simp [guard,Option.bind_eq_some] at ok
  exact ⟨t,mem,ok.1.1,ok.1.2,ok.2.1,ok.2.2.symm⟩

theorem byte_start (src : Spelling text t) :
    ((Document.parse path text).map.atScalar t.line t.column).byte = width (src.rows ++ src.before) := by
  have copy : text.toList = src.rows ++ src.before ++ (t.text.toList ++ src.rest) := by
    simpa [List.append_assoc] using src.exact_
  rw [src.line,src.column,(Position.doc ..).2,Position.atScalar src.boundary copy]
  rfl

/-- Even when the requested name spans multiple lexer tokens, the
    returned name token identifies its full original spelling. -/
theorem named (positive : 0 < n) (one : SingleLine key.toList)
    (hit : (Document.parse path text).findName key n col = some token) :
    Nonempty (Spelling text token) ∧ token.text = key ∧ token.line = n ∧ col ≤ token.column := by
  obtain ⟨t,mem,after_,starts,old,rfl⟩ := candidate hit
  obtain ⟨⟨src⟩,line⟩ := (Position.parsed path text n positive).source _ mem
  have not_empty : 0 < key.length := by
    obtain ⟨_,eq⟩ := (ViveProofs.Text.startsWith_iff ..).mp starts
    change 0 < key.toList.length
    have begin_ : 0 < t.text.toList.length := src.nonempty
    rw [eq,List.length_append];omega
  let front := src.rows ++ src.before
  have actual : text.toList = front ++ (t.text.toList ++ src.rest) := by simpa [front,List.append_assoc] using src.exact_
  have read : Suffix text (width front) (t.text.toList ++ src.rest) := ⟨front,String.ext actual,rfl⟩
  unfold raw at old
  rw [byte_start src,Position.source] at old
  obtain ⟨tail,eq⟩ := remainder read ((⟨width front⟩ : String.Pos) + key)
  rw [old] at eq
  have copy : text.toList = src.rows ++ src.before ++ key.toList ++ tail := by
    rw [actual,eq,←List.append_assoc]
  exact ⟨⟨⟨src.rows,src.before,tail,copy,src.boundary,src.prefix_,one,not_empty,src.line,src.column,rfl,src.single⟩⟩,rfl,line,after_⟩


end Navigation

end ViveProofs.Diagnostics.Editor
