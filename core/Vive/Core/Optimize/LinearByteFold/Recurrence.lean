-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init.Data.BitVec.Lemmas
import Init.Data.List.Range
import Init.Data.UInt.Bitwise

/-! Certify the additive byte table and advance one step of the recurrence. -/
namespace Vive.Core.LinearByteFold

abbrev Byte := BitVec 8
abbrev Word := BitVec 32
abbrev Table := Byte → Word

private def applyBasis : List (Nat × Word) → Byte → Word
  | [], _ => 0
  | (bit, value) :: rest, x =>
    (if x.getLsbD bit then value else 0) ^^^ applyBasis rest x

private theorem applyBasis_xor (basis : List (Nat × Word)) (x y : Byte) :
    applyBasis basis (x ^^^ y) = applyBasis basis x ^^^ applyBasis basis y := by
  induction basis with
  | nil => simp [applyBasis]
  | cons entry rest ih =>
    rcases entry with ⟨bit, value⟩
    simp only [applyBasis, BitVec.getLsbD_xor, ih]
    rw [show ((if x.getLsbD bit then value else 0) ^^^ applyBasis rest x) ^^^
          ((if y.getLsbD bit then value else 0) ^^^ applyBasis rest y) =
          ((if x.getLsbD bit then value else 0) ^^^ (if y.getLsbD bit then value else 0)) ^^^
          (applyBasis rest x ^^^ applyBasis rest y) by ac_rfl]
    cases x.getLsbD bit <;> cases y.getLsbD bit <;> simp

structure Linear (table : Table) : Prop where
  add : ∀ x y, table (x ^^^ y) = table x ^^^ table y

/-- Eight basis entries predict all 256 words. Checking every prediction proves
    additivity even when the initializer has arbitrary control flow. -/
def certify? (table : Table) : Option (PLift (Linear table)) :=
  let basis := (List.range 8).map fun i => (i, table (BitVec.ofNat 8 (2^i)))
  if valid : (List.range 256).all (fun i =>
      let b := BitVec.ofNat 8 i
      table b == applyBasis basis b) = true then
    have same (b : Byte) : table b = applyBasis basis b := by
      have h := List.all_eq_true.mp valid b.toNat (List.mem_range.mpr b.toFin.isLt)
      simpa using h
    some ⟨⟨fun x y => by rw [same (x ^^^ y), same x, same y, applyBasis_xor]⟩⟩
  else none

def step (t : Table) (s : Word) (b : Byte) : Word :=
  (s >>> 8) ^^^ t ((s.setWidth 8) ^^^ b)

private def wordStep (t : Table) (s : Word) (b : Byte) : Word :=
  let state := UInt32.ofBitVec s
  let key := state.toUInt8 ^^^ UInt8.ofBitVec b
  ((state >>> 8) ^^^ UInt32.ofBitVec (t key.toBitVec)).toBitVec

@[csimp] private theorem step_eq_wordStep : step = wordStep := by
  funext t s b
  rfl

end Vive.Core.LinearByteFold
