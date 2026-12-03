-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Endian.Word

/-! Read the eight octets of a packed word by significance.
    Packing these lanes is an exact inverse. Logic on packed
    words distributes over their corresponding octets. -/
namespace Vive.Core.Reference.Library.Bytes.Lanes

open Endian (Octets radix pack bits)
def lane (x : UInt64) := Endian.digit x.toNat
def assembled (f : Octets) := (pack f 8).toUInt64
def fill (b : UInt8) := assembled (fun _ => b)
def stream (x : UInt64) (n : Nat) : Octets := fun i => lane x (n-1-i)
def bytes (x : UInt64) := stream x 8

theorem asShift (x : UInt64) (lt : i<8) : lane x i = (x >>> (bits i).toUInt64).toUInt8 := by
  rw [Endian.high x lt]; apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8,Endian.rem_nat]; rfl
theorem outside (x : UInt64) (h : 8 ≤ i) : lane x i = 0 := by
  have le : radix 8 ≤ radix i := Nat.pow_le_pow_right (by decide) h
  have small : x.toNat < radix i := Nat.lt_of_lt_of_le x.toNat_lt le
  simp [lane,Endian.digit,Nat.div_eq_of_lt small]

theorem size (f : Octets) : pack f 8 < 2^64 := Endian.bounded ..
@[simp] theorem original (x : UInt64) : pack (lane x) 8 = x.toNat := Endian.repack _ _ x.toNat_lt
@[simp] theorem packed (f : Octets) : (assembled f).toNat = pack f 8 := UInt64.toNat_ofNat_of_lt' (size f)
theorem read (f : Octets) (h : i < 8) : lane (assembled f) i = f i := by
  unfold lane; rw [packed,Endian.unpack f h]
theorem repeated (b : UInt8) (h : i<8) : lane (fill b) i=b := read _ h

def high : UInt64 := 0x8080808080808080
def low : UInt64 := 0x7f7f7f7f7f7f7f7f
theorem highAt (h : i<8) : lane high i = 128 := repeated 128 h
theorem lowAt (h : i<8) : lane low i = 127 := repeated 127 h
theorem maxAt (h : i<8) : lane Endian.maxWord i = 255 := repeated 255 h
@[simp] theorem zeroAt (i : Nat) : lane 0 i=0 := by simp [lane,Endian.digit]

theorem equal (x y : UInt64) (h : ∀ i<8, lane x i=lane y i) : x=y := by
  apply UInt64.toNat_inj.mp; rw [←original x,←original y]; exact Endian.congr_pack h

@[simp] theorem band (x y : UInt64) (i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  by_cases lt : i<8
  · simp only [asShift _ lt,UInt64.shiftRight_and,UInt64.toUInt8_and]
  · simp only [outside _ (Nat.le_of_not_gt lt)]; rfl
@[simp] theorem bor (x y : UInt64) (i : Nat) : lane (x ||| y) i = lane x i ||| lane y i := by
  by_cases lt : i<8
  · simp only [asShift _ lt,UInt64.shiftRight_or,UInt64.toUInt8_or]
  · simp only [outside _ (Nat.le_of_not_gt lt)]; rfl
@[simp] theorem bxor (x y : UInt64) (i : Nat) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  by_cases lt : i<8
  · simp only [asShift _ lt,UInt64.shiftRight_xor,UInt64.toUInt8_xor]
  · simp only [outside _ (Nat.le_of_not_gt lt)]; rfl

/-- Shift a word toward lower significance by a whole number of bytes. -/
theorem right (x : UInt64) (h : k<8) (i) : lane (x >>> (bits k).toUInt64) i = lane x (i+k) := by
  rw [Endian.high x h]
  unfold lane Endian.digit
  rw [Endian.rem_nat,Endian.quotient,Nat.div_div_eq_div_mul]
  simp only [radix,Nat.pow_add,Nat.mul_comm]

end Vive.Core.Reference.Library.Bytes.Lanes
