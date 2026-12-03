-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Parsing.Guards

/-! Token grammar for the leading branch and direct assignment,
    over the maintained C scalar expression and place readers. -/
namespace ViveProofs.Renderer.ByteAccess.Parsing
open Vive.C
open Scalar (Expr Place Tokens)
open Views.Transfer

open Scalar.Parser (expression object)

/-- A negated test followed by its failure jump, or the absence of
    a conditional at this location. -/
inductive Preamble : Tokens → Option (Expr × String) → Tokens → Prop where
  | absent (empty : ∀ rest, ts ≠ .name "if" :: .symbol "(" :: rest) : Preamble ts none ts
  | present (test : expression {} ts = some (.unary .logicalNot cond_, .symbol ")" :: after))
      (failed : Scalar.Parser.jump after = some (target,rest)) :
      Preamble (.name "if" :: .symbol "(" :: ts) (some (cond_,target)) rest

theorem preamble_iff : preamble ts = some (guard_,rest) ↔ Preamble ts guard_ rest := by
  constructor
  · intro h
    unfold preamble at h
    split at h
    · obtain ⟨r,test,h⟩ := Option.bind_eq_some.mp h
      split at h
      · obtain ⟨⟨_,_⟩,bad,eq⟩ := Option.bind_eq_some.mp h
        cases Option.some.inj eq
        exact .present test bad
      · contradiction
    · cases Option.some.inj h
      exact .absent (by assumption)
  · intro h
    cases h with
    | absent h =>
      unfold preamble
      split
      · exact (h _ rfl).elim
      · rfl
    | present test failed => simp [preamble,test,failed]

inductive Assignment : Tokens → Operands → Tokens → Prop where
  | load (target : object {} ts = some (.outer dst, .symbol "=" :: rhs))
      (descriptor : object {} rhs = some (.outer (.field view "data"), .symbol "[" :: pos))
      (index_ : expression {} pos = some (idx, .symbol "]" :: .symbol ";" :: rest)) :
      Assignment ts ⟨view,idx,.load dst⟩ rest
  | store (descriptor : object {} ts = some (.outer (.field view "data"),.symbol "[" :: pos))
      (index_ : expression {} pos = some (idx, .symbol "]" :: .symbol "=" :: rhs))
      (source : expression {} rhs = some (.cast (.fixed ⟨false,.u8⟩) val,.symbol ";" :: rest)) :
      Assignment ts ⟨view,idx,.store val⟩ rest

theorem assignment_iff : operands ts = some (op,rest) ↔ Assignment ts op rest := by
  constructor
  · intro h
    unfold operands at h
    obtain ⟨p,first,h⟩ := Option.bind_eq_some.mp h
    split at h <;> try contradiction
    split at h <;> try contradiction
    all_goals
      obtain ⟨x,second,h⟩ := Option.bind_eq_some.mp h
      split at h <;> try contradiction
      obtain ⟨y,third,h⟩ := Option.bind_eq_some.mp h
      split at h <;> try contradiction
      cases Option.some.inj h
      first | exact .load first second third | exact .store first second third
  · intro h
    cases h <;> simp [operands, *]

end ViveProofs.Renderer.ByteAccess.Parsing
