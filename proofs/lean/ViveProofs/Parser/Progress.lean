-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.State

/-! Each successful expression consumes at least one token, even if
    the input cursor has no lexical proof. -/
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

theorem takeKeyword : Consumes takeKeyword := by
  intro s a t h
  obtain ⟨_,rfl⟩ := reads_takeKeyword.mp h
  exact .refl

theorem expectKeyword (word) : Consumes (expectKeyword word) := by
  intro s a t h
  obtain ⟨_,_,rfl⟩ := reads_expectKeyword.mp h
  exact .refl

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

theorem declaredName : Consumes declaredName := by
  intro s x t h
  obtain ⟨_,_,rfl⟩ := reads_declaredName.mp h
  exact .refl

theorem error (t : Token) (code msg : String) : Consumes (parseError t code msg : Parse α) :=
  fun _ _ _ h => (reads_error h).elim

theorem syntaxError (t : Token) (msg : String) : Consumes (Vive.Surface.syntaxError t msg : Parse α) :=
  error t _ msg

end Consumes

local macro "consuming" extra:term,* : tactic =>
  `(tactic| parser_motion [Consumes.first, Consumes.next, Consumes.cond, Consumes.discard, Consumes.take, Consumes.takeKeyword, Consumes.expectKeyword,
    Consumes.expect, Consumes.identifier, Consumes.declaredName, Consumes.error, Consumes.syntaxError, forward.expression, forward.argument,
    forward.operators, forward.postfixes, $[$extra:term],*])

theorem consumes_reference : Consumes reference := by
  intro s n t read
  obtain ⟨_,_,fields,_⟩ := reference_iff.mp read
  exact fields.span

theorem consumes_primary (tok word) : Consumes (Vive.Surface.Parser.primary tok word) := by
  rw [Vive.Surface.Parser.primary.eq_def]
  simp only [Vive.Surface.Parser.brackets]
  split <;> consuming

theorem consumes_expression (m) : Consumes (expression m) := by
  rw [expression]
  consuming consumes_primary

end ViveProofs.Parser
