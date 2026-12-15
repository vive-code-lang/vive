-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Operands
import Vive.Core.Reference.Primitive.Execution
import ViveProofs.Arithmetic.Representation

/-!
# Exact domains of the ambient casts

An invalid cast refuses before any host event. On valid inputs the
environment can return a typed result with its accrued status. For
truncation the numerical result always equals the integer part
encoded as a word. The lane model and checked Core scalar instruction
agree for signed and unsigned 32-bit and 64-bit destinations.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Vive.IEEE.Ambient

private theorem denied (env : Environment σ) (before after : σ) (f : α → Event) (x : Option α) :
    Execute env before (Action.ofOption f x) none after ↔ x = none ∧ after = before := by
  constructor
  · intro run
    cases x <;> cases run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact .refuse

theorem integer_refusal (env : Environment σ) (p : Precision) (k : IntKind) (x : UInt64) :
    (Instruction.fromInt p k).Exec env [x] before none after ↔ ¬ k.contains (k.integer x) ∧ after = before := by
  simp [Instruction.Exec, Instruction.inputs, Supplied, Port.width, Instruction.prepare, Instruction.prepareWith,
    Checks.specified, denied, IntKind.operand?]
  have := x.toNat_lt
  omega

theorem truncate_refusal (env : Environment σ) (p : Precision) (k : IntKind) (x : Raw p) :
    (Instruction.truncate p k).Exec env [wordBits x] before none after ↔ truncate? p k x = none ∧ after = before := by
  simp [Instruction.Exec, Instruction.inputs, Supplied, Port.width, Instruction.prepare, Instruction.prepareWith,
    Checks.specified, denied, bits_word, wordBits_nat, x.isLt]

theorem truncate_success (env : Environment σ) (p : Precision) (k : IntKind) (x : Raw p) :
    (Instruction.truncate p k).Exec env [wordBits x] before (some v) after ↔
      truncate? p k x = some v ∧ env (.truncate p k x v) before v after := by
  simp [Instruction.Exec, Instruction.inputs, Supplied, Port.width, Instruction.prepare, Instruction.prepareWith,
    Checks.specified, bits_word, wordBits_nat, x.isLt]
  cases truncate? p k x with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩; contradiction
  | some z =>
    constructor
    · intro h
      cases h with
      | invoke call valid =>
        cases (show v = z from valid)
        exact ⟨rfl,call⟩
    · rintro ⟨eq,call⟩
      cases Option.some.inj eq
      exact .invoke call rfl

theorem truncate_range (p : Precision) (k : IntKind) (x : Raw p) :
    truncate? p k x = some v ↔ ∃ z, integral (decode p x) = some z ∧ k.contains z ∧ wire z = v := by
  simp [truncate?, Option.bind_eq_some]

open Vive.Core (IntDomain IntRep intWord) in
/-- Compare the two executable casts at the full destination interval. -/
theorem truncate_reference (p : Precision) (k : IntKind) (x : Raw p) :
    let d := IntDomain.full ⟨k.signed, if k.power ≤ 32 then .u32 else .u64⟩
    truncate? p k x = Vive.Core.Reference.truncate? p d x := by
  let d := IntDomain.full ⟨k.signed, if k.power ≤ 32 then .u32 else .u64⟩
  have fit (n : Int) : d.contains n = true ↔ k.contains n := by
    cases k <;> simp [d, IntKind.signed, IntKind.power, IntKind.contains, IntDomain.full,
      IntDomain.contains, IntRep.lower, IntRep.upper, IntRep.bits,
      Vive.Core.IR.WordWidth.bits] <;> omega
  have low (n : Int) : wire n = intWord n := by
    apply UInt64.toNat_inj.mp
    change (BitVec.ofInt 64 n).toNat = _
    rw [BitVec.toNat_ofInt, encode_nat, Int.natCast_pow]
    rfl
  change truncate? p k x = Vive.Core.Reference.truncate? p d x
  simp only [truncate?, Vive.Core.Reference.truncate?]
  cases integral (decode p x) with
  | none => rfl
  | some n => simp [guard, fit, low]; split <;> rfl

end ViveProofs.Arithmetic.Ambient
