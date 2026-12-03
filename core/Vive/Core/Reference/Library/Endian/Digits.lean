-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model

/-! A field is a sequence of base-256 digits, with the least
    significant digit first in the mathematical representation.
    Packing and digit extraction are inverses at every width. -/
namespace Vive.Core.Reference.Library.Endian

abbrev Octets := Nat → UInt8
def radix (n : Nat) := 256^n
def bits (n : Nat) := 8*n
theorem power (n : Nat) : radix n = 2^(bits n) := by rw [bits,Nat.pow_mul]; rfl
theorem step (n : Nat) : radix (n+1) = radix n * 256 := Nat.pow_succ ..
theorem positive (n : Nat) : 0 < radix n := Nat.pow_pos (by decide)
theorem limit (h : n ≤ 8) : radix n ≤ 2^64 := Nat.pow_le_pow_right (n := 256) (by decide) h

def digit (x i : Nat) := (x / radix i).toUInt8
def tail (f : Octets) : Octets := fun i => f (i+1)
def pack : Octets → Nat → Nat
  | _,0 => 0
  | f,n+1 => (f 0).toNat + 256*pack (tail f) n
theorem digit_zero (x) : (digit x 0).toNat = x % 256 := by simp [digit,radix]
theorem digit_step (x i) : digit x (i+1) = digit (x/256) i := by
  rw [digit,step,Nat.mul_comm,digit,Nat.div_div_eq_div_mul]

theorem congr_pack {f g : Octets} (h : ∀ i<n, f i=g i) : pack f n = pack g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e := ih (f := tail f) (g := tail g) (fun i lt => h (i+1) (by omega))
    rw [pack,pack,h 0 (by omega),e]

theorem bounded (f : Octets) (n) : pack f n < radix n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have x := ih (tail f)
    have y := (f 0).toNat_lt
    rw [pack,step]; omega

theorem add_high (f : Octets) (n) : pack f (n+1) = pack f n + radix n*(f n).toNat := by
  induction n generalizing f with
  | zero => simp [pack,radix]
  | succ n ih =>
    rw [pack,ih,step,Nat.mul_add]
    change (f 0).toNat+(256*pack (tail f) n+256*(radix n*(f (n+1)).toNat)) =
      ((f 0).toNat+256*pack (tail f) n)+(radix n*256)*(f (n+1)).toNat
    rw [Nat.mul_comm (radix n) 256,Nat.mul_assoc,Nat.add_assoc]

private theorem high (f : Octets) (n) : pack f (n+1) / 256 = pack (tail f) n := by
  have y := (f 0).toNat_lt
  rw [pack]; omega

theorem unpack (f : Octets) (h : i<n) : digit (pack f n) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      apply UInt8.toNat_inj.mp
      have y := (f 0).toNat_lt
      rw [digit_zero,pack]; omega
    | succ i => rw [digit_step,high,ih _ (by omega)]; rfl

theorem repack (x n : Nat) (fit : x < radix n) : pack (digit x) n = x := by
  induction n generalizing x with
  | zero => change x < 1 at fit; change 0=x; omega
  | succ n ih =>
    have t : tail (digit x) = digit (x/256) := funext (digit_step x)
    have h : x/256 < radix n := by rw [step] at fit; omega
    rw [pack,digit_zero,t,ih _ h]; exact Nat.mod_add_div ..

end Vive.Core.Reference.Library.Endian
