-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Rules
import ViveProofs.Grammar.Angles

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

/-- Remove only virtual layout markers, retaining each located source token. -/
def erase (tokens : List Token) : List Token :=
  tokens.filter fun t => !marker t

private theorem erase_newline : erase (newline t :: ts) = erase ts := rfl
private theorem marked_indent (t : Token) : marker (indent t) := rfl
private theorem marked_dedent (t : Token) : marker (dedent t) := rfl

private theorem Shift.erase_start (shift : Shift t levels marks next) (ok : marker t = false) :
    erase (marks ++ t :: xs) = t :: erase xs := by
  cases shift <;> simp [erase, marked_indent, marked_dedent, List.filter_replicate, ok]

private theorem Rows.erased (h : Rows prev levels mode raw ts) : erase ts = raw := by
  induction h with
  | done =>
    rw [erase_newline]
    simp [erase, marked_dedent, List.filter_replicate]
  | same ok _ _ ih => simpa [erase, ok] using ih
  | continued ok _ _ _ ih =>
    unfold gap boundary
    split <;> (try split) <;> simp only [List.cons_append,List.nil_append,erase_newline] <;> simpa [erase,ok] using ih
  | next ok _ _ shift _ ih => rw [erase_newline, shift.erase_start ok, ih]

/-- Layout preserves the exact stream, including sites, ordinals and spellings. -/
theorem Valid.erase (h : Valid raw ts) : erase ts = raw := by
  cases h with
  | empty => rfl
  | start ok shift rows => rw [shift.erase_start ok, rows.erased]

/-- Undo contextual splitting of adjacent angle closers and layout
    insertion to recover the original located tokens. -/
theorem Valid.originals (h : Valid raw ts) (a : Angles.Expansion ts marks) :
    Layout.erase (marks.filterMap Angles.Mark.original) = raw := by
  rw [a.originals, h.erase]

end ViveProofs.Grammar.Layout
