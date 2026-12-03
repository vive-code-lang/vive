-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Path

/-! Scalar type references in the value profile. A contextual `host`
    introduces a monomorphic name when followed by an ordinary identifier.
    A bracketed result has two qualified names as its payloads. -/

namespace ViveProofs.Parser
open Vive.Surface

def Host (s : Cursor) := (token s).text = "host" ∧ validName (token s 1).text = true

inductive TypeForm : Cursor → TypeRef → Cursor → Prop
  | host (prefix_ : Host s) (name : Path (advance s) n t)
      (mono : (token t).text ≠ "[" ∧ (token t).text ≠ "<") : TypeForm s (.host n) t
  | named (plain : ¬ Host s) (name : Path s n t) (end_ : (token t).text ≠ "[") :
      TypeForm s (.named n) t
  | result (plain : ¬ Host s) (name : Path s n open_) (resultName : n.text = "Result")
      (bracket : (token open_).text = "[") (success : Path (advance open_) ok middle)
      (comma : (token middle).text = ",") (failure : Path (advance middle) err stop)
      (close : (token stop).text = "]") : TypeForm s (.result ok err) (advance stop)

theorem typeRef_iff : Reads typeRef s ty t ↔ TypeForm s ty t := by
  unfold typeRef
  simp only [reads_bind, reads_ite, reads_peek, reads_peekAt, reads_discard, reads_take, reads_expect,
    reference_iff, reads_error, reads_pure, pure_bind, and_assoc, exists_and_left, exists_eq_left']
  simp
  constructor
  · rintro (⟨open_, name, u, path, boundary, rfl, rfl⟩ | ⟨ordinary, n, u, path, rest⟩)
    · exact .host open_ path boundary
    have normal : ¬ Host s := by simpa [Host] using ordinary
    rcases rest with ⟨⟨end_, rfl⟩,rfl⟩ | ⟨_, ⟨bracket, rfl⟩, resultName, _, _, success, _,
      comma, _, _, failure, _, close, rfl, rfl⟩
    · exact .named normal path end_
    · exact .result normal path resultName bracket success comma failure close
  · intro h
    cases h with
    | host head path mono => exact .inl ⟨head, _, _, path, mono, rfl, rfl⟩
    | named ordinary name end_ =>
      exact .inr ⟨by simpa [Host] using ordinary, _, _, name, .inl ⟨⟨end_, rfl⟩, rfl⟩⟩
    | result normal name resultName bracket success comma failure close =>
      refine .inr ⟨by simpa [Host] using normal, _, _, name, .inr ?_⟩
      exact ⟨_, ⟨bracket,rfl⟩, resultName, _, _, success, by simp [comma], comma, _, _, failure,
        by simp [close], close, rfl, rfl⟩

theorem TypeForm.span (h : TypeForm s ty t) : Span s t ∧ s.pos < t.pos := by
  cases h with
  | host _ path _ =>
    exact ⟨Span.advance.trans path.span.1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) path.span.1.forward⟩
  | named _ path _ => exact path.span
  | result _ name _ _ left _ right _ =>
    have rest := (((Span.advance.trans left.span.1).trans .advance).trans right.span.1).trans .advance
    exact ⟨name.span.1.trans rest, Nat.lt_of_lt_of_le name.span.2 rest.forward⟩

end ViveProofs.Parser
