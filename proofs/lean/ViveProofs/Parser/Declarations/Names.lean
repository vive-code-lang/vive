-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Lists.Syntax

/-! Field groups and parameter contracts keep the located names in order.
Parentheses can explicitly denote the empty group. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Token)
open Vive.Surface.Parser (optionalNames)

abbrev MoreNames := Series (fun s => Vive.Surface.validName (token s).text) LocatedName

theorem MoreNames.syntax (h : MoreNames s ns t) (plain : PlainNames s) :
    Syntax g (.many (.token "IDENT")) s t := by
  induction h with
  | stop => exact .none
  | next _ first _ ih => exact (first.syntax plain).more (ih (plain.span first.span))

inductive NameGroup (s : Cursor) : Array Token → Cursor → Prop
  | omitted (no : (token s).text ≠ "(") : NameGroup s #[] s
  | given (h : Parens LocatedName s names.toList t) : NameGroup s names t

theorem optionalNames_iff : Reads optionalNames s names t ↔ NameGroup s names t := by
  simp [optionalNames, reads_ite, namesInParens_iff, and_assoc, exists_and_left]
  constructor
  · rintro (⟨_,body⟩ | ⟨no,rfl,rfl⟩)
    · exact .given body
    · exact .omitted no
  · intro h
    cases h with
    | omitted no => exact .inr ⟨no,rfl,rfl⟩
    | given body =>
      have op : (token s).text = "(" := by generalize names.toList = xs at body; cases body <;> assumption
      exact .inl ⟨op,body⟩

theorem NameGroup.span (h : NameGroup s ns t) : Span s t := by
  cases h with
  | omitted => exact .refl
  | given body => exact body.span (fun a => a.span)

def groupShape := Grammar.Rule.optional (parensShape (.token "IDENT"))

theorem NameGroup.syntax (h : NameGroup s ns t) (plain : PlainNames s) : Syntax g groupShape s t := by
  cases h with
  | omitted => exact .absent
  | given body => exact (body.syntax (fun a => a.span) (fun a => a.syntax) plain).present

end ViveProofs.Parser.Declarations
