-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.State

/-! Successful primary, expression, statement and block reads each
    consume at least one token. These bounds hold in either profile
    for every input cursor, including cursors without a lexical proof. -/
namespace ViveProofs.Parser
open Vive.Surface
open scoped Pass.Recursion

def Consumes (p : Parse α) := Sound (fun s _ t => Span (advance s) t) p

namespace Consumes

theorem first (p : Parse α) (q : α → Parse β) (hp : Consumes p) (hq : ∀ a, Advances (q a)) :
    Consumes (p >>= q) := by
  intro s b t h
  obtain ⟨_,_,a,b⟩ := (reads_bind ..).mp h
  exact (hp _ _ _ a).trans (hq _ _ _ _ b)

theorem next (p : Parse α) (q : α → Parse β) (hp : Advances p) (hq : ∀ a, Consumes (q a)) :
    Consumes (p >>= q) := by
  intro s b t h
  obtain ⟨_,u,a,b⟩ := (reads_bind ..).mp h
  have left := hp _ _ _ a
  have before : Span (advance s) (advance u) := ⟨left.same,Nat.succ_le_succ left.forward⟩
  exact before.trans (hq _ _ _ _ b)

theorem cond [Decidable b] (p q : Parse α) (hp : Consumes p) (hq : Consumes q) :
    Consumes (if b then p else q) := by
  split <;> assumption

theorem discard (p : Parse α) (h : Consumes p) : Consumes (discard p) := by
  intro s x t d
  obtain ⟨a,read⟩ := (reads_discard p).mp d
  exact h _ _ _ read

theorem take : Consumes take := by
  intro s x t h
  obtain ⟨_,rfl⟩ := reads_take.mp h
  exact .refl

theorem expect (word) : Consumes (expect word) := by
  intro s x t h
  obtain ⟨_,rfl⟩ := reads_expect.mp h
  exact .refl

theorem identifier : Consumes identifier := by
  intro s x t h
  obtain ⟨_,_,rfl⟩ := reads_identifier.mp h
  exact .refl

theorem error (t : Token) (code msg : String) : Consumes (parseError t code msg : Parse α) :=
  fun _ _ _ h => (reads_error h).elim

theorem syntaxError (t : Token) (msg : String) : Consumes (Vive.Surface.syntaxError t msg : Parse α) :=
  error t _ msg

end Consumes

local macro "consuming" extra:term,* : tactic =>
  `(tactic| cursor_motion Consumes.first, Consumes.next, Consumes.cond, Consumes.discard, Consumes.take,
    Consumes.expect, Consumes.identifier, Consumes.error, Consumes.syntaxError, advances_number, advances_application,
    advances_recordCall, advances_typeRef, advances_payloads, advances_close, advances_heads, forward.expression, forward.argument,
    forward.block, forward.branchBody, forward.statement, forward.operators, forward.postfixes, $[$extra:term],*)

theorem consumes_reference : Consumes reference := by
  unfold reference referenceFields
  consuming

theorem consumes_typeRef : Consumes typeRef := by
  unfold typeRef
  consuming consumes_reference, advances_reference

theorem consumes_primary (tok mode word) : Consumes (Vive.Surface.Parser.primary tok mode word) := by
  rw [Vive.Surface.Parser.primary.eq_def]
  simp only [Vive.Surface.Parser.brackets]
  simp only [Vive.Surface.Parser.arguments, Vive.Surface.Parser.commaList,Vive.Surface.Parser.matchArms,Vive.Surface.Parser.braces]
  split <;> consuming

theorem consumes_expression (m) : Consumes (expression m) := by
  rw [expression]
  consuming consumes_primary

theorem consumes_statementFrom (tok) : Consumes (statementFrom tok) := by
  rw [statementFrom.eq_def]
  simp only [Vive.Surface.Parser.assignmentOp, Vive.Surface.Parser.returned,Vive.Surface.Parser.locatedStatement,Vive.Surface.Parser.matchArms,Vive.Surface.Parser.braces]
  split <;> consuming

theorem consumes_statement : Consumes statement := by
  rw [statement]
  simp only [Vive.Surface.Parser.locatedStatement]
  consuming consumes_statementFrom

theorem consumes_block : Consumes block := by
  rw [block]
  unfold Vive.Surface.Parser.braces
  consuming

end ViveProofs.Parser
