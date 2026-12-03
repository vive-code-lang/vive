-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Total
import ViveProofs.Parser.WholeBody

/-! User-facing errors in the ordinary source entry point. A failure
    either belongs to the scalar scan or carries the source path, site,
    parser diagnostic code and message supplied by the value reader. -/
namespace ViveProofs.Parser.Total
open Vive.Surface
open Grammar.Lexer (Scan)
open scoped Pass.Recursion

theorem Diagnostic.nonempty (h : Diagnostic path msg) : msg ≠ "" := by
  obtain ⟨site,code,detail,_,eq⟩ := h
  intro empty
  rw [empty,failAt] at eq
  have len := congrArg String.length (Except.error.inj eq)
  have colon : (toString ":").length = 1 := rfl
  simp [colon] at len

theorem Preserves.failure (ok : Preserves p s) (read : Pass.finish p s = .error msg) : Diagnostic s.path msg := by
  unfold Pass.finish at read
  cases h : p s with
  | ok _ _ => rw [h] at read; contradiction
  | error e t =>
    rw [h] at read
    cases read
    exact (ok.diagnostic h).2

theorem expression_diagnostic (input : Input s) (floor : 0 < m)
    (read : Pass.finish (expression m) s = .error msg) : Diagnostic s.path msg :=
  ((results input).value m floor).failure read

theorem statement_diagnostic (input : Input s)
    (read : Pass.finish statement s = .error msg) : Diagnostic s.path msg :=
  (results input).stmt.failure read

theorem block_diagnostic (input : Input s)
    (read : Pass.finish block s = .error msg) : Diagnostic s.path msg :=
  (results input).body.failure read

theorem parseBody_diagnostic (read : parseBody path text line collect = .error msg) :
    Scan false path (.atPosition line 1) text.toList (.error msg) ∨ Diagnostic path msg := by
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  unfold parseBody at read
  cases source : lex path text line with
  | error e =>
    left
    simp [source,bind,Except.bind] at read
    apply Grammar.Lexer.lex_iff.mp
    simp [source,read,Except.map]
  | ok ts =>
    right
    let s := beginBody path ts collect
    have input : Input s := Input.ofLex source (by simp [s,beginBody,Cursor.hasPlace])
    have body := input.readers.body
    have ok : After s run := by
      unfold run
      resolve After.expect
    rw [source] at read
    change (Pass.finish run s >>= fun (b,t) => pure (b,t.collectedCalls.getD [])) = .error msg at read
    cases hit : Pass.finish run s with
    | error e =>
      simp [bind,Except.bind,hit] at read
      cases read
      exact ok.start.failure hit
    | ok val => simp [bind,Except.bind,hit,pure,Except.pure] at read

end ViveProofs.Parser.Total
