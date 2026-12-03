-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Parsing.Parts

/-! A complete direct transfer includes a guard consistent with
    its operands and a final jump. The suffix belongs to the caller. -/
namespace ViveProofs.Renderer.ByteAccess.Parsing
open Vive.C
open Scalar (Expr Place Tokens)
open Views.Transfer

inductive Parsed : Tokens → Views.Transfer → Tokens → Prop where
  | transfer (before : Preamble ts guard_ first) (assign : Assignment first op second)
      (next : Scalar.Parser.jump second = some (target,after))
      (test : Conditions op (guard_.map Prod.fst) check) :
      Parsed ts ⟨op,check,target,guard_.map Prod.snd⟩ after

theorem parse_iff : Views.Transfer.parse ts = some (t,after) ↔ Parsed ts t after := by
  constructor
  · intro h
    obtain ⟨⟨_,_⟩,before,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨_,_⟩,assign,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨⟨_,_⟩,next,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,test,h⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj h
    exact .transfer (preamble_iff.mp before) (assignment_iff.mp assign) next (conditions_iff.mp test)
  · intro p
    cases p with
    | transfer before assign next test =>
      simp [Views.Transfer.parse,preamble_iff.mpr before,assignment_iff.mpr assign,next,conditions_iff.mpr test]

theorem read_iff : Views.Transfer.read text = some t ↔
    ∃ ts, Scalar.Lexer.tokenize text = some ts ∧ Parsed ts t [] := by
  constructor
  · intro h
    obtain ⟨ts,lex,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨pair,seen,h⟩ := Option.bind_eq_some.mp h
    split at h
    · cases Option.some.inj h
      exact ⟨ts,lex,parse_iff.mp seen⟩
    · contradiction
  · rintro ⟨ts,lex,seen⟩
    simp [Views.Transfer.read,lex,parse_iff.mpr seen]

theorem Parsed.unique (p : Parsed ts t tail) (q : Parsed ts other rest) : t = other ∧ tail = rest :=
  Prod.mk.inj (Option.some.inj ((parse_iff.mpr p).symm.trans (parse_iff.mpr q)))

private theorem Conditions.absent_iff (g : Conditions op expr checks_) :
    expr = none ↔ checks_ = ⟨.omitted,false⟩ := by
  cases g with
  | absent => simp
  | room r => cases r <;> simp
  | width => simp
  | both => simp

/-- Exactly unchecked transfers omit the failure continuation. -/
theorem Parsed.failure (p : Parsed ts t after) : t.failure = none ↔ t.checks = ⟨.omitted,false⟩ := by
  cases p with
  | transfer _ _ _ test =>
    simpa using test.absent_iff

theorem Parsed.load (p : Parsed ts t after) (read : t.action = .load dst) : t.checks.size = false := by
  cases p with
  | transfer _ _ _ test =>
    suffices ∀ {op expr c}, Conditions op expr c → op.action = .load dst → c.size = false from this test read
    intro op expr c h actual
    cases h <;> first | rfl | simp_all

end ViveProofs.Renderer.ByteAccess.Parsing
