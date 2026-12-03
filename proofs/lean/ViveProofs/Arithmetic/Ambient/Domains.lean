-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Operands

/-!
# Exact domains of the ambient casts

An invalid cast refuses before any host event. On valid inputs the
environment can return a typed result with its accrued status. For
truncation the numerical result always equals the integer part
encoded as a word. The checked 32-bit and unsigned-word conversions
of the loop model implement the same mathematical domains.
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

private theorem checked32 (signed : Bool) (z : Int) :
    (do guard (fitsInt32 signed z); return wire z) =
      (if (if signed then IntKind.i32 else .u32).contains z then some (wire z) else none) := by
  cases signed <;> simp [IntKind.contains, IntKind.signed, IntKind.power, fitsInt32, guard] <;> split <;> rfl

theorem int32_model (p : Precision) (signed : Bool) (x : Raw p) :
    truncInt32? p signed x = truncate? p (if signed then .i32 else .u32) x := by
  unfold truncInt32? truncate?
  cases decode p x <;> try rfl
  simp only [integral, whole, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact checked32 _ _

theorem wire_nat (n : Nat) : wire (n : Int) = n.toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp [wire, BitVec.toNat_ofInt]
  rfl

private theorem unsigned_model (q : Nat) (neg : Bool) :
    (do guard ((!neg || q == 0) && q < UInt64.size); return q.toUInt64) =
      (if IntKind.u64.contains (if neg then -(q : Int) else q)
       then some (wire (if neg then -(q : Int) else q)) else none) := by
  cases neg with
  | false =>
    have eq : IntKind.u64.contains (q : Int) ↔ q < UInt64.size := by
      simp [IntKind.contains, IntKind.power, IntKind.signed, UInt64.size]; omega
    simp [eq, wire_nat, guard]; split <;> rfl
  | true =>
    have eq : IntKind.u64.contains (-(q : Int)) ↔ q = 0 := by
      simp [IntKind.contains, IntKind.power, IntKind.signed]; omega
    by_cases z : q = 0
    · subst q; rfl
    · simp [eq, z, guard]

theorem word_model (p : Precision) (x : Raw p) : truncWord? p x = truncate? p .u64 x := by
  unfold truncWord? truncate?
  cases decode p x <;> try rfl
  simp only [integral, whole, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  exact unsigned_model _ _

end ViveProofs.Arithmetic.Ambient
