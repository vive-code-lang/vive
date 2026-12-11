-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Declarations.Lists

/-! Field groups and parameter contracts keep the located names in order.
Parentheses can explicitly denote the empty group. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Token identifier)
open Vive.Surface.Parser (commaList namesInParens optionalNames)

inductive Name (s : Cursor) : Token → Cursor → Prop
  | token (valid : Named s (Parser.token s).text) : Name s (Parser.token s) (advance s)

theorem name_iff : Reads identifier s n t ↔ Name s n t := by
  rw [reads_identifier]
  exact ⟨fun ⟨e,v,t⟩ => by cases e; cases t; exact .token v,
    fun h => by cases h; exact ⟨rfl,by assumption,rfl⟩⟩

theorem Name.span (h : Name s n t) : Span s t := by cases h; exact .advance

theorem Name.syntax (h : Name s n t) (plain : PlainNames s) : Syntax g (.token "IDENT") s t := by
  cases h with | token v => exact .ident (plain _ v)

abbrev MoreNames := Series (fun s => Vive.Surface.validName (token s).text) Name

theorem MoreNames.syntax (h : MoreNames s ns t) (plain : PlainNames s) :
    Syntax g (.many (.token "IDENT")) s t := by
  induction h with
  | stop => exact .none
  | next _ first _ ih => exact (first.syntax plain).more (ih (plain.span first.span))

theorem names_iff : Reads (commaList identifier) s xs t ↔ Separated Name s xs.toList t := by
  rw [commaList_iff]
  exact ⟨fun h => h.map (fun _ _ _ => name_iff.mp), fun h => h.map (fun _ _ _ => name_iff.mpr)⟩

theorem namesInParens_iff : Reads namesInParens s ns t ↔ Parens Name s ns.toList t := by
  rw [namesInParens,parens_iff]
  exact ⟨fun h => h.map (fun _ _ _ => name_iff.mp), fun h => h.map (fun _ _ _ => name_iff.mpr)⟩

inductive NameGroup (s : Cursor) : Array Token → Cursor → Prop
  | omitted (no : (token s).text ≠ "(") : NameGroup s #[] s
  | given (h : Parens Name s names.toList t) : NameGroup s names t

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
