-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Tokens
import ViveProofs.Diagnostics.Editor.Navigation.Headers.After
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Parts

/-! A complete procedure name consists of a source spelling or consecutive frame parts, with the exact UTF-16 endpoint range. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)
open Position (Spelling Before)
open Grammar.Lexer (SingleLine)
open Parser.Operands (render)
open Lean.Lsp (Range)

structure Printed (path text : String) (line col : Nat) (ident : String) (site : Token × Token) where
  at_ : Nat
  keyword : Token
  leading_ : leading (Document.parse path text) line col = some at_
  found : ((Document.parse path text).row line)[at_]? = some keyword
  proc : ProcedureKeyword keyword
  parts : List Token
  tail_ : List Token
  next : rest (Document.parse path text) (line-1) (at_+1) = parts ++ tail_
  first_ : parts.head? = some site.1
  last_ : parts.getLast? = some site.2
  normalized : render parts = ident
  tokens : ∀ t ∈ parts, Nonempty (Spelling text t) ∧ Before keyword t

theorem After.printed (h : After (Document.parse path text) ident line col site) (positive : 0 < line) :
    Nonempty (Printed path text line col ident site) := by
  obtain ⟨i,⟨head,kw,hit,proc⟩,word⟩ := h
  obtain ⟨parts,tail_,eq,first_,last_,full⟩ := word.parts
  exact ⟨⟨i,kw,head,hit,proc,parts,tail_,eq,first_,last_,full,fun _ mem =>
    scanned positive hit (eq.symm ▸ List.mem_append_left tail_ mem)⟩⟩

inductive Written (path text : String) (line col : Nat) (ident : String) : Token × Token → Prop
  | parts (source : Printed path text line col ident site) : Written path text line col ident site
  | direct (source : Spelling text t) (name : t.text = ident) (row : t.line = line) (after_ : col ≤ t.column) :
      Written path text line col ident (t,t)

theorem spelled (positive : 0 < line) (one : SingleLine ident.toList)
    (hit : (Document.parse path text).findProcedure ident line col = some site) : Written path text line col ident site := by
  rcases field.mp hit with h|⟨_,t,raw,rfl⟩
  · obtain ⟨src⟩ := h.printed positive
    exact .parts src
  obtain ⟨⟨src⟩,eq,loc,c⟩ := Navigation.named positive one raw
  exact .direct src eq loc c

private theorem front {ts : List Token} (h : ts.head? = some t) : t ∈ ts := by cases ts <;> simp_all

theorem Printed.different (src : Printed path text line col ident site) : src.keyword ≠ site.1 := by
  have next := (src.tokens _ (front src.first_)).2
  intro eq
  rw [←eq] at next
  unfold Position.Before Position.Ahead at next
  have width : 0 < src.keyword.text.length := by rcases src.proc with h | h <;> rw [h] <;> decide
  simp at next
  omega

theorem Written.endpoints (h : Written path text line col ident site) :
    Nonempty (Spelling text site.1) ∧ Nonempty (Spelling text site.2) := by
  cases h with
  | direct loc => exact ⟨⟨loc⟩,⟨loc⟩⟩
  | parts p => exact ⟨(p.tokens _ (front p.first_)).1,(p.tokens _ (List.mem_of_getLast? p.last_)).1⟩

theorem Written.range (h : Written path text line col ident site) :
    ∃ first_ : Spelling text site.1, ∃ last_ : Spelling text site.2,
      (Document.parse path text).span site = ⟨first_.area.start,last_.area.end⟩ := by
  obtain ⟨⟨first_⟩,⟨last_⟩⟩ := h.endpoints
  exact ⟨first_,last_,by rw [←first_.span (path := path),←last_.span (path := path)]; rfl⟩

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
