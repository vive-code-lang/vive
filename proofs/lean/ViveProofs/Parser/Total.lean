-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Operators
import ViveProofs.Parser.Total.Boundary

/-! Definedness of the mutually recursive production expression parsers.
    The terminal marker and the name scope are the only
    input hypotheses. The proof counts remaining tokens and includes
    malformed syntax. A diagnostic preserves the input context and
    ending cursor just as a successful read does. -/
namespace ViveProofs.Parser.Total
open Vive.Surface Lean.Order
open scoped Pass.Recursion

private theorem termStart (tok word) (q : Expr → Parse α) (terminal : Terminal base.tokens)
    (kids : Readers (advance base)) (f : ∀ x, After (advance base) (q x)) :
    After base (Vive.Surface.Parser.primary tok word >>= q) :=
  After.consumed _ _ (After.primary terminal kids _ _) (consumes_primary _ _) f

theorem After.expression (term : Terminal base.tokens) (reads : Readers (Parser.advance base))
    (m) (positive : 0 < m) : After base (Vive.Surface.expression m) := by
  have inside : Terminal (Parser.advance base).tokens := term
  have own := reads.value 12 (by decide)
  rw [Vive.Surface.expression]
  resolve leadingKeyword, termStart, After.postfix, After.operators

structure Input (s : Cursor) : Prop where
  terminal : Terminal s.tokens
  scope : ¬Named s "<eof>"

theorem Input.next (h : Input s) (move : Span s t) : Input t :=
  ⟨h.terminal.next move,fun name => h.scope (move.named.mp name)⟩

theorem Input.ofLex (source : lex path text line = .ok s.tokens) (scope : s.hasPlace "<eof>" = false) : Input s :=
  ⟨lex_terminal source,by simp [scope]⟩

theorem Input.ofMixed (source : lex path text line = .ok s.tokens) (scope : s.hasPlace "<eof>" = false) :
    Input s := ⟨lex_terminal source,by simp [scope]⟩

/-- Each recursive subread follows a consumed leading token. The
    terminal case emits a diagnostic before entering such a subread. -/
theorem results (input : Input s) (m) (pos : 0 < m) : Preserves (expression m) s := by
  by_cases last : (token s).text = "<eof>"
  · have b : Boundary s := ⟨last,input.scope⟩
    exact (b.value m).preserves
  have children : Readers (advance s) := by
    constructor
    intro n positive u span
    have smaller := input.terminal.smaller last span
    exact results (input.next (Span.advance.trans span)) n positive
  exact (After.expression input.terminal children m pos).start
termination_by remaining s

theorem Input.readers (input : Input s) : Readers s :=
  ⟨fun m pos _ move => results (input.next move) m pos⟩

/-- Even a diagnostic differs from the bottom value of the flat order. -/
theorem defined (input : Input s) (pos : 0 < floor) : expression floor s ≠ ⊥ :=
  (results input _ pos).defined input.terminal

end ViveProofs.Parser.Total
