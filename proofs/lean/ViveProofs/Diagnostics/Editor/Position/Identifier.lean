-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Position.Point
import ViveProofs.Grammar.Identifier

/-! An identifier starting at the same UTF-16 position in two scans of the same text is the same complete source token. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Position

open Vive.Editor
open Vive.Surface (Token validName)
open Grammar.Lexer (Name)
open Text (width)

private theorem byte_split {xs ys left right : List Char} (eq : xs ++ left = ys ++ right) (same : width xs = width ys) :
    xs = ys ∧ left = right := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,eq⟩
    | cons c cs => have pos := c.utf8Size_pos; simp at same; omega
  | cons c cs ih =>
    cases ys with
    | nil => have pos := c.utf8Size_pos; simp at same; omega
    | cons d ds =>
      obtain ⟨rfl,copy⟩ := List.cons.inj eq
      obtain ⟨head,tail⟩ := ih copy (by simpa using same)
      exact ⟨congrArg (List.cons c) head,tail⟩

theorem Spelling.part (w : Spelling text tok) : text.toList = (w.rows ++ w.before) ++ (tok.text.toList ++ w.rest) := by
  simpa only [List.append_assoc] using w.exact_

theorem Spelling.aligned (s : Spelling text t) (r : Spelling text u) (eq : s.area.start = r.area.start) :
    s.rows ++ s.before = r.rows ++ r.before ∧ t.text.toList ++ s.rest = u.text.toList ++ r.rest := by
  rw [s.segment,r.segment] at eq
  change point (s.rows ++ s.before) = point (r.rows ++ r.before) at eq
  have byte := congrArg (Document.offset (Document.fileMap text)) eq
  rw [inverted s.part,inverted r.part] at byte
  exact byte_split (s.part.symm.trans r.part) (String.Pos.mk.inj byte)

private theorem CompleteToken.liftName (ok : Name xs) (h : CompleteToken mode ys b) (eq : xs ++ a = ys ++ b) : Grammar.Lexer.Lexeme i ys := by
  cases xs with
  | nil => cases ok
  | cons c cs =>
    cases ys with
    | nil => exact h.valid.not_nil.elim
    | cons d ds =>
      have same := (List.cons.inj eq).1
      cases same
      by_cases prefix_ : c = 'b' ∧ ds.head? = some '"'
      · obtain ⟨rfl,hit⟩ := prefix_
        cases ds with
        | nil => contradiction
        | cons d ds =>
          cases Option.some.inj hit
          exact .binary h.valid.binary_tail
      exact .name (h.valid.as_name ok.1 prefix_)

theorem CompleteToken.identifier (h : CompleteToken i xs a) (j : CompleteToken m ys b) (eq : xs ++ a = ys ++ b) (ok : Name xs) : xs = ys := by
  have also := CompleteToken.liftName (i := i) ok j eq
  exact (List.append_inj eq (Nat.le_antisymm (j.longest _ _ eq.symm (.name ok)) (h.longest _ _ eq also))).1

theorem Scanned.identifier (s : Scanned text t) (r : Scanned text u) (eq : s.toSpelling.area.start = r.toSpelling.area.start)
    (valid : validName t.text) : t = u := by
  obtain ⟨pre,tail⟩ := s.toSpelling.aligned r.toSpelling eq
  obtain ⟨_,h⟩ := s.maximal
  obtain ⟨_,j⟩ := r.maximal
  have word : Name t.text.toList := (Grammar.Lexical.name_iff _).mp (Bool.and_eq_true_iff.mp valid).1
  have copy : t.text = u.text := String.ext (h.identifier j tail word)
  calc
    t = _ := s.identity
    _ = _ := by rw [pre,copy]
    _ = u := r.identity.symm

end Position

end ViveProofs.Diagnostics.Editor
