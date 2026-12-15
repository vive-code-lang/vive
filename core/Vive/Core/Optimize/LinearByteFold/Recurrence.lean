-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init.Data.BitVec.Lemmas
import Init.Data.UInt.Bitwise
import Vive.Analysis.Indexed
import Vive.BitMask

/-! Certify the additive byte table and advance one step of the recurrence. -/
namespace Vive.Core.LinearByteFold

abbrev Byte := BitVec 8
abbrev Word := BitVec 32
abbrev Table := Byte → Word

/-- Apply the first `k` columns of a GF(2) matrix, starting at the low bit. -/
@[specialize column] def sumBits (column : Nat → BitVec m) (x : BitVec n) : Nat → BitVec m
  | 0 => .zero m
  | k+1 => sumBits column x k ^^^ (if BitMask.contains x.toNat k then column k else .zero m)

theorem sumBits_succ (column : Nat → BitVec m) (x : BitVec n) (k : Nat) :
    sumBits column x (k+1) = sumBits column x k ^^^ (if x.getLsbD k then column k else 0) := rfl

theorem sumBits_xor (column : Nat → BitVec m) (x y : BitVec n) (k : Nat) :
    sumBits column (x ^^^ y) k = sumBits column x k ^^^ sumBits column y k := by
  induction k with
  | zero => simp [sumBits]
  | succ k ih =>
    simp only [sumBits_succ, ih, BitVec.getLsbD_xor]
    have select (a b : Bool) (value : BitVec m) :
        (if a ^^ b then value else 0) = (if a then value else 0) ^^^ (if b then value else 0) := by
      cases a <;> cases b <;> simp
    rw [select]
    ac_rfl

structure Linear (table : Table) : Prop where
  add : ∀ x y, table (x ^^^ y) = table x ^^^ table y

/-- Eight basis entries predict all 256 words. Checking every prediction proves
    additivity even when the initializer has arbitrary control flow. -/
def certify? (table : Table) : Option (PLift (Linear table)) :=
  let basis := Array.ofFn fun i : Fin 8 => table (BitVec.twoPow 8 i)
  let column (i : Nat) := basis[i]!
  if valid : ∀ b : Fin 256, table ⟨b⟩ = sumBits column (⟨b⟩ : Byte) 8 then
    have same (b : Byte) : table b = sumBits column b 8 := valid b.toFin
    some ⟨⟨fun x y => by simp only [same, sumBits_xor]⟩⟩
  else none

def step (t : Table) (s : Word) (b : Byte) : Word :=
  (s >>> 8) ^^^ t ((s.setWidth 8) ^^^ b)

@[inline] private def wordStep (t : Table) (s : Word) (b : Byte) : Word :=
  let state := UInt32.ofBitVec s
  let key := state.toUInt8 ^^^ UInt8.ofBitVec b
  ((state >>> 8) ^^^ UInt32.ofBitVec (t key.toBitVec)).toBitVec

@[csimp] private theorem step_eq_wordStep : step = wordStep := by
  funext t s b
  rfl

end Vive.Core.LinearByteFold
