-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ByteAccess
import ViveProofs.Renderer.ByteIO.Layout

/-! Unsigned conditions in native byte accesses. Expressions denote
    their supplied values throughout this statement. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

structure Names where
  view : String
  pos : String
  value : String := ""
  dst : String := ""

structure Inputs where
  length : UInt64
  pos : UInt64
  value : UInt64 := 0
  flags : String → Bool := fun _ => false

inductive Test where
  | byteRoom
  | byteFits
  | atEnd
  | tooShort (stop : UInt64)
  | field (width : Nat)
  | exceeds (max : UInt64)
  | either (flag : String) (test : Test)
  | unlessFlag (flag : String) (test : Test)
  deriving Repr, DecidableEq

def Test.code (a : Names) : Test → String
  | .byteRoom => a.pos ++ " < " ++ a.view ++ ".len"
  | .byteFits => a.value ++ " <= UINT8_MAX"
  | .atEnd => "offset >= " ++ a.view ++ ".len"
  | .tooShort stop => a.view ++ ".len < UINT64_C(" ++ toString stop ++ ")"
  | .field n => a.view ++ ".len < " ++ toString n ++ " || offset > " ++ a.view ++ ".len - " ++ toString n
  | .exceeds n => "value > UINT64_C(" ++ toString n ++ ")"
  | .either flag t => "(" ++ flag ++ " || " ++ t.code a ++ ")"
  | .unlessFlag flag t => "(!" ++ flag ++ " && (" ++ t.code a ++ "))"

def Test.eval (v : Inputs) : Test → Bool
  | .byteRoom => decide (v.pos < v.length)
  | .byteFits => decide (v.value ≤ 255)
  | .atEnd => decide (v.pos ≥ v.length)
  | .tooShort stop => decide (v.length < stop)
  | .field n => v.length < n.toUInt64 || v.pos > v.length - n.toUInt64
  | .exceeds n => decide (v.value > n)
  | .either flag t => v.flags flag || t.eval v
  | .unlessFlag flag t => !v.flags flag && t.eval v

/-- Extent expected by the reference machine, using mathematical
    addition even for the largest possible UInt64 offset. -/
def Room (v : Inputs) (l : ByteLayout) : Prop := v.pos.toNat + l.bytes ≤ v.length.toNat

instance (v : Inputs) (l : ByteLayout) : Decidable (Room v l) := by unfold Room; infer_instance

theorem byte_room (v : Inputs) : Test.byteRoom.eval v = true ↔ Room v .u8 := by
  simp [Test.eval,Room,ByteLayout.bytes,UInt64.lt_iff_toNat_lt]
  omega

/-- Short-circuiting avoids the unsigned subtraction when length is
    smaller than the field. On the other path subtraction is exact. -/
theorem short_field (v : Inputs) (n : Nat) (bound : n ≤ 8) :
    (Test.field n).eval v = false ↔ v.pos.toNat+n ≤ v.length.toNat := by
  have bytes : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' (by change n < 2^64; omega)
  simp only [Test.eval,Bool.or_eq_false_iff,decide_eq_false_iff_not,UInt64.not_lt]
  by_cases full : n.toUInt64 ≤ v.length
  · simp only [full,true_and,UInt64.le_iff_toNat_le,UInt64.toNat_sub_of_le _ _ full,bytes]
    have := UInt64.le_iff_toNat_le.mp full
    omega
  · have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp full)
    simp only [full,false_and,false_iff]
    omega

def addresses (original : Arg) (pos : UInt64) :=
  match original with
  | .lit n => n = pos
  | .reg _ => True

theorem addresses_of_read (at_ : Reference.readArg s arg = .ok pos) : addresses arg pos := by
  cases arg with
  | reg => trivial
  | lit n => exact Except.ok.inj at_

def short (l : ByteLayout) : Arg → Option Test
  | .lit n => (l.literalEnd? n).map Test.tooShort
  | .reg _ => some (if l == .u8 then .atEnd else .field l.bytes)

theorem u8_test (l : ByteLayout) : (l == .u8) = true ↔ l = .u8 := by cases l <;> decide

theorem short_iff (same : addresses arg v.pos) :
    (∃ test, short l arg = some test ∧ test.eval v = false) ↔ Room v l := by
  cases arg with
  | lit n =>
    cases same
    have h := l.literalEnd?_fits v.pos v.length
    change _ ↔ v.pos.toNat + l.bytes ≤ v.length.toNat
    rw [←h]
    cases e : l.literalEnd? v.pos <;> simp [short,e,Test.eval,UInt64.not_lt]
  | reg i =>
    simp only [short,u8_test]
    split
    · subst l
      simp [Test.eval,Room,ByteLayout.bytes,UInt64.le_iff_toNat_le]
      omega
    · simpa [Room] using short_field v l.bytes (ByteIO.width l).2

theorem short_some (same : addresses arg v.pos) (h : short l arg = some test) :
    test.eval v = false ↔ Room v l := by simpa [h] using short_iff (l := l) same

theorem short_none (same : addresses arg v.pos) (h : short l arg = none) :
    ¬Room v l := by rw [← short_iff same,h]; simp

end ViveProofs.Renderer.ByteAccess
