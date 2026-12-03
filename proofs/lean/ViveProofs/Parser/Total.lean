-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total.Operators
import ViveProofs.Parser.Total.Boundary

/-! Definedness of the mutually recursive production parsers in either
    input profile. The terminal marker and the name scope are the only
    input hypotheses. The proof counts remaining tokens and includes
    malformed syntax. A diagnostic preserves the input context and
    ending cursor just as a successful read does. -/
namespace ViveProofs.Parser.Total
open Vive.Surface Lean.Order
open scoped Pass.Recursion

private theorem termStart (tok flag word) (q : Expr → Parse α) (terminal : Terminal base.tokens)
    (kids : Readers (advance base)) (f : ∀ x, After (advance base) (q x)) :
    After base (Vive.Surface.Parser.primary tok flag word >>= q) :=
  After.consumed _ _ (After.primary terminal kids _ _ _) (consumes_primary _ _ _) f

theorem After.expression (term : Terminal base.tokens) (reads : Readers (Parser.advance base))
    (m) (positive : 0 < m) : After base (Vive.Surface.expression m) := by
  have inside : Terminal (Parser.advance base).tokens := term
  have own := reads.value 12 (by decide)
  rw [Vive.Surface.expression]
  resolve leading, termStart, After.postfix, After.operators

structure Input (s : Cursor) : Prop where
  terminal : Terminal s.tokens
  scope : ¬Named s "<eof>"

theorem Input.next (h : Input s) (move : Span s t) : Input t :=
  ⟨h.terminal.next move,by simpa [Named,move.names] using h.scope⟩

theorem Input.ofLex (source : lex path text line = .ok s.tokens) (scope : s.hasPlace "<eof>" = false) : Input s :=
  ⟨lex_terminal source,by simp [Named,marker_invalid,scope]⟩

theorem Input.ofMixed (source : lexMixed path text line = .ok s.tokens) (scope : s.hasPlace "<eof>" = false) :
    Input s := ⟨mixed_terminal source,by simp [Named,marker_invalid,scope]⟩

structure Results (s : Cursor) : Prop where
  value : ∀ m, 0 < m → Preserves (expression m) s
  stmt : Preserves statement s
  body : Preserves block s

/-- Each recursive subread follows a consumed leading token. The
    terminal case emits a diagnostic before entering such a subread. -/
theorem results (input : Input s) : Results s := by
  by_cases last : (token s).text = "<eof>"
  · have b : Boundary s := ⟨last,input.scope⟩
    exact ⟨fun m _ => (b.value m).preserves, b.stmt.preserves,b.body.preserves⟩
  have ih (u) (span : Span (advance s) u) : Results u := by
    have smaller := input.terminal.smaller last span
    exact results (input.next (Span.advance.trans span))
  have children : Readers (advance s) :=
    ⟨fun m pos u span => (ih u span).value m pos, fun u span => (ih u span).stmt, fun u span => (ih u span).body⟩
  exact ⟨fun m pos => (After.expression input.terminal children m pos).start,
    (After.statement input.terminal children).start,(After.block input.terminal children).start⟩
termination_by remaining s

theorem Input.readers (input : Input s) : Readers s :=
  ⟨fun m pos _ move => (results (input.next move)).value m pos,fun _ move => (results (input.next move)).stmt,
    fun _ move => (results (input.next move)).body⟩

/-- These parser results differ from the bottom value of the flat
    order defining the recursive group, including diagnostic results. -/
theorem defined (input : Input s) (pos : 0 < floor) :
    expression floor s ≠ ⊥ ∧ statement s ≠ ⊥ ∧ block s ≠ ⊥ :=
  let ok := results input
  ⟨(ok.value _ pos).defined input.terminal,ok.stmt.defined input.terminal,ok.body.defined input.terminal⟩

end ViveProofs.Parser.Total
