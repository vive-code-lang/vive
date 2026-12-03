-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-!
# UTF-8 bytes at a source cursor

The leading byte contains the remaining high bits of a Unicode scalar.
Each continuation carries a six-bit digit, in descending significance.
Byte offsets inside that scalar in the original string read the
corresponding elements of its encoding.
-/

namespace ViveProofs.Text

def encodeScalar (n : Nat) : List Nat :=
  if n ≤ 0x7f then [n]
  else if n ≤ 0x7ff then [0xc0 + n / 64, 0x80 + n % 64]
  else if n ≤ 0xffff then [0xe0 + n / 4096, 0x80 + n / 64 % 64, 0x80 + n % 64]
  else [0xf0 + n / 262144, 0x80 + n / 4096 % 64, 0x80 + n / 64 % 64, 0x80 + n % 64]

theorem scalar_range (c : Char) :
    c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat ≤ 0x10ffff) := by
  have h := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at h
  unfold Char.toNat
  omega

private theorem division (b : UInt8) :
    (b &&& 0x3f ||| 0x80).toNat = 0x80 + b.toNat % 64 ∧
    (b &&& 0x1f ||| 0xc0).toNat = 0xc0 + b.toNat % 32 ∧
    (b &&& 0x0f ||| 0xe0).toNat = 0xe0 + b.toNat % 16 ∧
    (b &&& 0x07 ||| 0xf0).toNat = 0xf0 + b.toNat % 8 := by
  have table : ∀ i : Fin 256,
      (UInt8.ofFin i &&& 63 ||| 128).toNat = 128 + (UInt8.ofFin i).toNat % 64 ∧
      (UInt8.ofFin i &&& 31 ||| 192).toNat = 192 + (UInt8.ofFin i).toNat % 32 ∧
      (UInt8.ofFin i &&& 15 ||| 224).toNat = 224 + (UInt8.ofFin i).toNat % 16 ∧
      (UInt8.ofFin i &&& 7 ||| 240).toNat = 240 + (UInt8.ofFin i).toNat % 8 := by decide +kernel
  simpa only [UInt8.ofFin_toFin] using table b.toFin

theorem encodeScalar_eq (c : Char) :
    (String.utf8EncodeChar c).map UInt8.toNat = encodeScalar c.toNat := by
  have h := scalar_range c
  simp only [String.utf8EncodeChar, encodeScalar, Char.toNat, UInt32.le_iff_toNat_le,
    UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  split <;> try split <;> try split
  all_goals
    simp only [List.map_cons, List.map_nil, List.cons.injEq, division, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt32.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, and_true]
    omega

theorem Suffix.bound (h : Suffix s i (c :: cs)) (off : j < c.utf8Size) :
    i + j < s.utf8ByteSize := by
  rw [h.size, width_cons]
  omega

theorem Suffix.getByteAt (h : Suffix s i (c :: cs)) (off : j < c.utf8Size) :
    s.getUtf8Byte (i+j) (h.bound off) = (String.utf8EncodeChar c)[j]'(by simpa using off) := by
  obtain ⟨before,rfl,rfl⟩ := h
  have size : (before.flatMap String.utf8EncodeChar).length = width before := String.size_toUTF8 (String.mk before)
  change ((before ++ c :: cs).flatMap String.utf8EncodeChar)[width before+j]'_ = _
  simp only [List.flatMap_append, List.flatMap_cons]
  rw [List.getElem_append_right (by omega)]
  simp only [size, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simpa using off)]

def ContinuationByte (n : Nat) : Prop := 0x80 ≤ n ∧ n ≤ 0xbf

/-- Canonical encoding of one scalar. The restricted second bytes
    exclude overlong sequences, surrogates and values above U+10FFFF. -/
def ScalarEncoding : List Nat → Prop
  | [a] => a ≤ 0x7f
  | [a,b] => 0xc2 ≤ a ∧ a ≤ 0xdf ∧ ContinuationByte b
  | [a,b,c] => 0xe0 ≤ a ∧ a ≤ 0xef ∧ (a = 0xe0 → 0xa0 ≤ b) ∧ (a = 0xed → b ≤ 0x9f) ∧
      ContinuationByte b ∧ ContinuationByte c
  | [a,b,c,d] => 0xf0 ≤ a ∧ a ≤ 0xf4 ∧ (a = 0xf0 → 0x90 ≤ b) ∧ (a = 0xf4 → b ≤ 0x8f) ∧
      ContinuationByte b ∧ ContinuationByte c ∧ ContinuationByte d
  | _ => False

theorem encodeScalar_valid (c : Char) : ScalarEncoding (encodeScalar c.toNat) := by
  have h := scalar_range c
  unfold encodeScalar
  split <;> try split <;> try split
  all_goals simp only [ScalarEncoding, ContinuationByte]; omega

theorem utf8EncodeChar_valid (c : Char) :
    ScalarEncoding ((String.utf8EncodeChar c).map UInt8.toNat) := by
  rw [encodeScalar_eq]
  exact encodeScalar_valid c

/-- Numeric payload; used on lists satisfying ScalarEncoding. -/
def scalarValue : List Nat → Nat
  | [a] => a
  | [a,b] => (a-0xc0)*64 + (b-0x80)
  | [a,b,c] => ((a-0xe0)*64 + (b-0x80))*64 + (c-0x80)
  | [a,b,c,d] => (((a-0xf0)*64 + (b-0x80))*64 + (c-0x80))*64 + (d-0x80)
  | _ => 0

theorem scalarValue_encode (n : Nat) : scalarValue (encodeScalar n) = n := by
  unfold encodeScalar
  split <;> try split <;> try split
  all_goals simp only [scalarValue] <;> omega

theorem ScalarEncoding.valid (h : ScalarEncoding bs) : (scalarValue bs).isValidChar := by
  unfold ScalarEncoding at h
  split at h <;> simp_all only [scalarValue, ContinuationByte, Nat.isValidChar] <;> omega

theorem ScalarEncoding.canonical (h : ScalarEncoding bs) : encodeScalar (scalarValue bs) = bs := by
  unfold ScalarEncoding at h
  split at h <;> simp_all only [scalarValue, ContinuationByte, encodeScalar, if_true]
  all_goals split <;> try split <;> try split
  all_goals simp only [List.cons.injEq, reduceCtorEq, true_and, and_true] <;> omega

theorem ScalarEncoding.character (h : ScalarEncoding bs) :
    (String.utf8EncodeChar (Char.ofNat (scalarValue bs))).map UInt8.toNat = bs := by
  rw [encodeScalar_eq]
  have val : (Char.ofNat (scalarValue bs)).toNat = scalarValue bs := by
    rw [Char.ofNat, dif_pos h.valid]
    rfl
  rw [val, h.canonical]

theorem scalarEncoding_iff :
    ScalarEncoding bs ↔ ∃ c, (String.utf8EncodeChar c).map UInt8.toNat = bs :=
  ⟨fun h => ⟨_, h.character⟩, fun ⟨c,e⟩ => e ▸ utf8EncodeChar_valid c⟩

theorem encode_injective (h : (String.utf8EncodeChar a).map UInt8.toNat =
    (String.utf8EncodeChar b).map UInt8.toNat) : a = b := by
  rw [encodeScalar_eq, encodeScalar_eq] at h
  have n := congrArg scalarValue h
  simp only [scalarValue_encode] at n
  simpa only [Char.ofNat_toNat] using congrArg Char.ofNat n

theorem continuation (inside : b ∈ (String.utf8EncodeChar c).tail) : ContinuationByte b.toNat := by
  have n : b.toNat ∈ ((String.utf8EncodeChar c).map UInt8.toNat).tail := by
    rw [← List.map_tail]
    exact List.mem_map.mpr ⟨b,inside,rfl⟩
  rw [encodeScalar_eq] at n
  unfold encodeScalar at n
  split at n <;> try split at n <;> try split at n
  all_goals simp at n <;> unfold ContinuationByte <;> omega

theorem wide_byte (wide : 128 ≤ c.toNat) (contained : b ∈ String.utf8EncodeChar c) :
    128 ≤ b.toNat := by
  have n : b.toNat ∈ (String.utf8EncodeChar c).map UInt8.toNat := List.mem_map.mpr ⟨b,contained,rfl⟩
  rw [encodeScalar_eq] at n
  unfold encodeScalar at n
  split at n <;> try split at n <;> try split at n
  all_goals simp at n; omega

theorem ascii_encoding (ascii : c.toNat ≤ 127) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  unfold String.utf8EncodeChar
  rw [if_pos (show c.val ≤ 127 from ascii)]
  rfl

theorem lead_value (c : Char) : (lead c).toNat < 128 ↔ c.toNat < 128 := by
  constructor
  · intro small
    by_cases narrow : c.toNat < 128
    · exact narrow
    unfold lead at small
    have := wide_byte (c := c) (by omega) (List.getElem_mem (n := 0) (by simp [c.utf8Size_pos]))
    omega
  · intro small
    simp only [lead, ascii_encoding (by omega : c.toNat ≤ 127), List.getElem_cons_zero, Nat.toUInt8, UInt8.toNat_ofNat']
    omega

theorem Suffix.interior (h : Suffix s i (c :: cs)) (off : j < c.utf8Size) (positive : j ≠ 0) :
    ContinuationByte (s.getUtf8Byte (i+j) (h.bound off)).toNat := by
  rw [h.getByteAt off]
  apply continuation (c := c)
  have bound : j < (String.utf8EncodeChar c).length := by simpa
  have tail : j-1 < (String.utf8EncodeChar c).tail.length := by simp; omega
  have mem := List.getElem_mem tail
  simpa only [List.getElem_tail, Nat.sub_add_cancel (by omega : 1 ≤ j)] using mem

end ViveProofs.Text
