-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Primitive
import ViveProofs.Renderer.Floating.Ambient.Guards

/-!
# Equality of the parsed and specified ambient actions

With a complete input frame and the required guard, parsing the C
primitive gives the same refusal or environment request as the numeric
specification. The result includes the full host state. No floating
request occurs on refusal. The theorem is parametric in the ordinary
returns of the environment and applies to both pointer and value
parameters.
-/

namespace ViveProofs.Renderer.Floating.Ambient

open Vive.IEEE Vive.IEEE.Ambient Vive.C.Floating.Ambient

private theorem bits_nat (fit : x.toNat < 2^p.width) : (bits p x).toNat = x.toNat := by
  simp [bits, BitVec.toNat_setWidth, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt fit]

private theorem test_fromInt (p : Precision) (k : IntKind) (x : UInt64) :
    (Test.required (.fromInt p k)).rejects x = narrowRejects k x := by cases k <;> rfl

private theorem fromInt_action (p : Precision) (k : IntKind) (x : UInt64) :
    (if (Test.required (.fromInt p k)).rejects x then some Action.refuse else unchecked.fromInt p k x) =
    Checks.specified.fromInt p k x := by
  rw [test_fromInt]
  unfold Checks.specified
  dsimp only
  rw [← operand_eq]
  cases narrowRejects k x <;> rfl

private theorem truncate_action (k : IntKind) (fit : x.toNat < 2^p.width) :
    (if (Test.required (.truncate p k)).rejects x then some Action.refuse else unchecked.truncate p k (bits p x)) =
      Checks.specified.truncate p k (bits p x) := by
  have eq := truncate_iff p k (bits p x)
  rw [bits_nat fit] at eq
  simp only [Test.required, Test.rejects, unchecked, Checks.specified, eq]
  cases truncate? p k (bits p x) <;> rfl

private theorem single (supplied : Supplied [port] xs) : ∃ x, xs = [x] ∧ x.toNat < 2^port.width := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl, supplied.1⟩
    | cons => exact supplied.2.elim

private theorem prepare_rule (op : Instruction) (xs : List UInt64) (given : Supplied op.inputs xs) :
    (if (Test.required op).rejects (xs.headD 0) then some Action.refuse else op.prepareWith unchecked xs) =
      op.prepare xs := by
  cases op with
  | fromInt p k =>
    obtain ⟨x, rfl, _⟩ := single given
    exact fromInt_action p k x
  | truncate p k =>
    obtain ⟨x, rfl, fit⟩ := single given
    exact truncate_action k fit
  | convert | binary | compare | fma | sqrt | rint =>
    simp only [Test.required, Test.rejects, Bool.false_eq_true, ↓reduceIte, Instruction.prepare,
      Instruction.prepareWith]
    split <;> first | rfl | contradiction

theorem prepare_eq (a : Adapter) (test : a.test = Test.required a.operation)
    (given : Supplied a.operation.inputs xs) : a.prepare xs = a.operation.prepare xs := by
  rw [Adapter.prepare, test]
  exact prepare_rule _ _ given

theorem execution_iff (a : Adapter) (test : a.test = Test.required a.operation)
    (env : Environment σ) (xs : List UInt64) (before : σ) (result : Option UInt64) (after : σ) :
    a.Exec env xs before result after ↔ a.operation.Exec env xs before result after := by
  unfold Adapter.Exec Instruction.Exec
  by_cases valid : Supplied a.operation.inputs xs
  · rw [prepare_eq a test valid]
  · simp [valid]

end ViveProofs.Renderer.Floating.Ambient
