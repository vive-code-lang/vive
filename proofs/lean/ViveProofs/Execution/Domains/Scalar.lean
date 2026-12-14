-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Integer
import ViveProofs.Execution.Domains.Projection

/-! The primitive scalar producers of constrained integers and Boolean bits. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open Result

private theorem bits {test : Bool} : Denotes .boolean (.word (if test then 1 else 0)) := by
  cases test <;> first | exact .inl rfl | exact .inr rfl

theorem scalar {g : Env} (h : Values g.records g.slots s) (types : HasOperands g (.scalar dst expr))
    (run : scalarResult s expr = .ok (some v)) : Valid g.records (g.ty dst) v := by
  obtain ⟨shape,refs,words⟩ := types
  change Scalar g (g.ty dst) expr at shape
  cases expr <;> simp only [Scalar] at shape
  case integer op a b =>
    obtain ⟨_,first,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨w,eval,rfl⟩ := Option.map_eq_some.mp (Except.ok.inj run)
    have result := integer h shape first eval
    have ty := shape.1
    split at ty
    · rw [ty.1] at result ⊢; exact Valid.boolean result
    cases eq : g.ty dst <;> rw [eq] at ty result <;> first | contradiction | exact Valid.integer result | exact Valid.plain rfl
  case toInt k d i =>
    have ty := shape.1
    cases eq : g.ty dst <;> rw [eq] at ty <;> first | contradiction | exact Valid.plain rfl | skip
    cases Option.some.inj ty
    apply Valid.integer
    intro _
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨w,eval,rfl⟩ := Option.map_eq_some.mp (Except.ok.inj run)
    obtain ⟨n,_,passed⟩ := Option.bind_eq_some.mp eval
    simp only [guard] at passed
    split at passed <;> try contradiction
    rename_i inside
    exact ⟨n,inside,congrArg _ (Option.some.inj passed).symm⟩
  case copy i =>
    obtain ⟨_,hit,run⟩ := bind_ok run
    cases run
    rw [shape]
    operand_facts at refs
    exact h.get refs.1 (slot_value hit)
  case project =>
    obtain ⟨_,read,done⟩ := bind_ok run
    cases done
    exact h.place shape read
  case boolSet b =>
    cases run
    rw [shape]
    exact Valid.boolean bits
  case boolXor a b =>
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    rw [shape.1]
    exact Valid.boolean bits
  all_goals first | rw [shape.1]; exact Valid.plain rfl | rw [shape]; exact Valid.plain rfl

end ViveProofs.Execution.Domains
