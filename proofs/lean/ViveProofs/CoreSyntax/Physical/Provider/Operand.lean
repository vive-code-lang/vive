-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Provider

/-! Resolve an effect operand at its first matching formal.
    The stored ordinal and the value used for checking agree. -/
namespace ViveProofs.CoreSyntax.Physical.Provider
open Vive.Core (Slot)
open Vive.Frontend.Provider (operand)

inductive First (name : String) : List Slot → Nat → Slot → Prop
  | here (same : s.name = name) : First name (s :: rest) 0 s
  | there (other : s.name ≠ name) (step : First name rest i target) : First name (s :: rest) (i+1) target

private theorem find : operand.find name n slots = .ok (i,s) ↔ ∃ j, First name slots j s ∧ i = n + j := by
  induction slots generalizing n with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,bad,_⟩; cases bad
  | cons head tail ih =>
    rw [operand.find]
    by_cases same : head.name = name
    · simp only [beq_iff_eq,same,if_true,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨0,.here same,rfl⟩
      · rintro ⟨_,h,rfl⟩
        cases h with
        | here => exact ⟨rfl,rfl⟩
        | there no => contradiction
    · simp only [beq_iff_eq,same,if_false,ih]
      constructor
      · rintro ⟨j,step,eq⟩; exact ⟨j+1,.there same step,by omega⟩
      · rintro ⟨_,h,eq⟩
        cases h with
        | here => contradiction
        | there _ step => exact ⟨_,step,by omega⟩

theorem operand_iff : operand slots name = .ok (i,s) ↔ First name slots i s := by
  simp [operand,find]

theorem First.atIndex (a : First name slots i s) : slots[i]? = some s ∧ s.name = name := by
  induction a with
  | here same => exact ⟨rfl,same⟩
  | there _ _ ih => exact ih

theorem First.ordinal (a : First name slots i s) : slots.findIdx? (·.name == name) = some i := by
  induction a with
  | here same => simp [same]
  | there other _ ih => simp [other,ih]

end ViveProofs.CoreSyntax.Physical.Provider
