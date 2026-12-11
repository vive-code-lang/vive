-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.LiteralTable
import ViveProofs.Codes.Lookup.Word

/-! A table word fits its width. A big-endian row maps the first
    byte to the most significant octet of the declared width. -/
namespace ViveProofs.CoreSyntax.Physical.Tables
open Vive.Core (WordWidth tableWidth)
open Vive.Core.WordTable (maxWord)
open Codes.Lookup (word natural)

def spelling : WordWidth → String
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64"

def Spells (s : String) (wd : WordWidth) := s = spelling wd ∨ (s = "word" ∧ wd = .u64)

theorem width_iff : tableWidth s = .ok wd ↔ Spells s wd := by
  constructor
  · intro h
    by_cases full : s = "word"
    · subst s
      exact .inr ⟨rfl, (Except.ok.inj h).symm⟩
    left
    simp only [tableWidth, Vive.Core.IR.WordWidth.storageName, beq_iff_eq, full, ↓reduceIte] at h
    cases eq : Vive.Core.IR.WordWidth.ofName? s <;> simp [eq] at h
    cases h
    unfold Vive.Core.IR.WordWidth.ofName? at eq
    split at eq <;> cases eq <;> rfl
  · rintro (rfl | ⟨rfl,rfl⟩)
    · cases wd <;> rfl
    · rfl

def Fits (width : WordWidth) (n : UInt64) := n.toNat < 2 ^ width.bits

theorem maxValue (w : WordWidth) : (maxWord w).toNat + 1 = 2 ^ w.bits := by cases w <;> decide

theorem fits_iff : Fits wd n ↔ ¬ n > maxWord wd := by
  have := maxValue wd
  change _ ↔ ¬ (maxWord wd < n)
  rw [UInt64.lt_iff_toNat_lt]
  unfold Fits; omega

theorem byte_fits (b : UInt8) : Fits .u8 b.toUInt64 := by
  unfold Fits
  rw [UInt8.toNat_toUInt64]
  exact b.toNat_lt

theorem span (w : WordWidth) : w.bits / 8 ≤ 8 := by cases w <;> decide

private theorem power (w : WordWidth) : 256 ^ (w.bits / 8) = 2 ^ w.bits := by cases w <;> decide

private theorem natural_lt (bytes : List UInt8) (start : n < 256 ^ k) :
    natural n bytes < 256 ^ (k + bytes.length) := by
  induction bytes generalizing n k with
  | nil => simpa [natural] using start
  | cons b bytes ih =>
    have byte := b.toNat_lt
    have next : n * 256 + b.toNat < 256 ^ (k+1) := by rw [Nat.pow_succ]; omega
    have len : k + (b::bytes).length = k+1+bytes.length := by simp; omega
    rw [len]
    exact ih next

theorem word_bound {bytes : List UInt8} (short : bytes.length ≤ 8) : (word bytes).toNat < 256 ^ bytes.length := by
  rw [Codes.Lookup.word_eq short]
  simpa using natural_lt bytes (n := 0) (k := 0) (by decide)

theorem big_value {wd : WordWidth} {bytes : List UInt8} (width : bytes.length = wd.bits / 8) :
    (word bytes).toNat = natural 0 bytes := Codes.Lookup.word_eq (width ▸ span wd)

theorem big_fits {wd : WordWidth} {bytes : List UInt8} (width : bytes.length = wd.bits / 8) : Fits wd (word bytes) := by
  have bound := word_bound (width ▸ span wd)
  simpa [Fits,width,power] using bound

end ViveProofs.CoreSyntax.Physical.Tables
