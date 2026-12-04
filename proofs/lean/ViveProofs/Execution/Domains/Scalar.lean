-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Integer

/-! The primitive scalar producers of constrained integers and Boolean bits. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open Result

def ScalarOnly (t : Ty) : ScalarInstr → Bool
  | .project .. => !refined t
  | _ => true

private theorem bits {test : Bool} : Denotes .boolean (.word (if test then 1 else 0)) := by
  cases test <;> first | exact .inl rfl | exact .inr rfl

theorem scalar {g : Env} (h : Values g.slots s) (types : HasOperands g (.scalar dst expr))
    (enabled : ScalarOnly (g.ty dst) expr) (run : scalarResult s expr = .ok (some v)) : Denotes (g.ty dst) v := by
  obtain ⟨shape,refs,words⟩ := types
  change Scalar g (g.ty dst) expr at shape
  cases expr <;> simp only [Scalar] at shape
  case integer op a b =>
    obtain ⟨_,first,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨w,eval,rfl⟩ := Option.map_eq_some.mp (Except.ok.inj run)
    exact integer h shape first eval
  case copy i =>
    obtain ⟨_,hit,run⟩ := bind_ok run
    cases run
    rw [shape]
    operand_facts at refs
    exact h.get refs.1 (slot_value hit)
  case project => exact Denotes.plain (by simpa [ScalarOnly] using enabled)
  case boolSet b =>
    cases run
    rw [shape]
    exact bits
  case boolXor a b =>
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    rw [shape.1]
    exact bits
  all_goals first | rw [shape.1]; trivial | rw [shape]; trivial

end ViveProofs.Execution.Domains
