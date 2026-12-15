-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Spelling
import ViveProofs.Grammar.Layout.Bracket

/-! The physical table layout derives the maintained multiline
    production, including empty tables and the final comma.
    The rule for a full header consumes its ordinary prefix
    followed by this bracketed production. -/
namespace ViveProofs.Parser.Family
open Grammar (Rules Rule Supplies)
open Grammar.Rule (ref literal optional many)
local infixr:60 " ⋅ " => Rule.seq
namespace Form
open Vive.Surface (Token)
open Grammar (Derives)
open Grammar.Layout (Brackets vocabulary newline Unmarked carry)

private theorem wordMark {x : Token} (h : Grammar.Layout.marker x = false) (name : x.text = n) :
    Derives g vocabulary (literal n) [x] := .literal (by simp [vocabulary,Grammar.Lexical.vocabulary,h,name])

theorem line : Derives g vocabulary gap [newline t] := .token rfl

private theorem after (h : Derives g vocabulary contents xs) : Derives g vocabulary interior (xs ++ [newline t]) := by
  cases h with
  | seq data comma => rw [List.append_assoc]; exact .seq data (.present (.seq comma line))

private theorem markedMiddle (h : Derives g vocabulary (optional contents) xs) :
    Derives g vocabulary (optional interior) (xs ++ Brackets.suffix xs) := by
  cases h with
  | absent => exact .absent
  | present some_ =>
    cases xs with
    | nil => exact .absent
    | cons x more => exact .present (after some_)

private theorem introduction (h : Derives g vocabulary leading pre) (t : Derives g vocabulary (ref "family-rows") xs) :
    Derives g vocabulary staticHead (pre ++ xs) := by
  cases h with
  | seq a rest =>
    cases rest with
    | seq b tail =>
      cases tail with
      | seq c d =>
        simp only [List.append_assoc]
        exact .seq a (.seq b (.seq c (.seq d t)))

theorem Written.marked (schema : StaticSchema g) (h : Written g p) (ok : Unmarked p.raw) :
    Derives g vocabulary (ref "static-header") (p.lead ++ p.wrapped) := by
  obtain ⟨prefix_,inside⟩ := List.forall_mem_append.mp ok
  obtain ⟨open_,after_⟩ := List.forall_mem_cons.mp inside
  obtain ⟨items_,end_⟩ := List.forall_mem_append.mp after_
  have table : Derives g vocabulary multiline p.wrapped :=
    .seq (wordMark open_ h.left) (.seq line (.seq (markedMiddle (carry h.middle items_)) (wordMark (end_ _ (.head _)) h.right)))
  have rows := schema.rules "family-rows" multiline (by simp [staticShapes]) _ table
  exact schema.rules "static-header" staticHead (by simp [staticShapes]) _ (introduction (carry h.lead prefix_) rows)

end Form

end ViveProofs.Parser.Family
