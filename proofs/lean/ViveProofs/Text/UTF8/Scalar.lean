-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.UTF8.Bits

/-! One scalar at a byte cursor. The first byte chooses the length and
    the continuation bytes determine a unique scalar. -/
namespace ViveProofs.Text.UTF8

private theorem char_eq (a b : Char) : a = b ↔ a.val.toNat = b.toNat := by
  rw [Char.ext_iff, ←UInt32.toNat_inj]
  rfl

private theorem checked {p : Prop} [Decidable p] {u : UInt32} (valid : p → u.isValidChar) (c : Char) :
    (if h : p then some (Char.mk u (valid h)) else none) = some c ↔ p ∧ u.toNat = c.toNat := by
  split <;> simp_all only [Option.some.injEq, char_eq, true_and, false_and, reduceCtorEq]

private theorem guarded {p : Prop} [Decidable p] (v : Unit) :
    guard p = some v ↔ p := by
  cases v
  unfold guard
  split <;> simp_all <;> contradiction

private theorem branch (p : Prop) [Decidable p] (yes no : Option α) :
    (if p then yes else no) = some x ↔ (p ∧ yes = some x) ∨ (¬p ∧ no = some x) := by
  by_cases h : p <;> simp [h]

/-- A canonical byte sequence carrying this scalar value. -/
def Scalar (bytes : List UInt8) (c : Char) : Prop :=
  ScalarEncoding (bytes.map UInt8.toNat) ∧ scalarValue (bytes.map UInt8.toNat) = c.toNat

theorem scalar_iff : Scalar bs c ↔ String.utf8EncodeChar c = bs := by
  constructor
  · rintro ⟨form, eq⟩
    apply (List.map_inj_right (fun _ _ h => UInt8.toNat_inj.mp h)).mp
    rw [encodeScalar_eq, ←eq, form.canonical]
  · rintro rfl
    refine ⟨utf8EncodeChar_valid c, ?_⟩
    rw [encodeScalar_eq, scalarValue_encode]

private theorem read_iff (src : ByteArray) (i : Nat) (ch : Char) :
    String.utf8DecodeChar? src i = some ch ↔
      ∃ a, src[i]? = some a ∧
        (Scalar [a] ch ∨
        (∃ b, src[i+1]? = some b ∧ Scalar [a,b] ch) ∨
        (∃ b, src[i+1]? = some b ∧ ∃ c, src[i+2]? = some c ∧ Scalar [a,b,c] ch) ∨
        (∃ b, src[i+1]? = some b ∧ ∃ c, src[i+2]? = some c ∧ ∃ d, src[i+3]? = some d ∧ Scalar [a,b,c,d] ch)) := by
  unfold String.utf8DecodeChar?
  simp only [Option.bind_eq_bind, Option.bind_eq_some, guarded, checked, branch, Option.some.injEq, char_eq,
    beq_iff_eq, Bool.and_eq_true, headers, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    UInt8.toNat_toUInt32, UInt32.toNat_ofNat, Nat.reduceMod, Nat.reducePow, payload_two, payload_three, payload_four,
    reduceCtorEq, and_false, or_false, exists_const]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  simp only [and_or_left, ←exists_and_left]
  repeat' first | apply or_congr | apply exists_congr; intro _ | apply and_congr_right; intro _
  all_goals
    simp only [Scalar, ScalarEncoding, scalarValue, ContinuationByte, List.map_cons, List.map_nil]
    constructor <;> intro clause <;> simp_all <;> omega

private theorem slot (src : ByteArray) (i : Nat) : src[i]? = src.data.toList[i]? := by
  rw [Array.getElem?_toList]
  rfl

private theorem step (src : ByteArray) (i : Nat) :
    b :: bs <+: src.data.toList.drop i ↔ src[i]? = some b ∧ bs <+: src.data.toList.drop (i+1) := by
  rw [slot, ←List.head?_drop, ←List.tail_drop]
  cases src.data.toList.drop i <;> simp [List.cons_prefix_cons, eq_comm]

/-- Successful decoding identifies exactly the canonical UTF-8 encoding
    at this byte offset. The remaining bytes may be arbitrary. -/
theorem decodeChar_iff (src : ByteArray) (i : Nat) (c : Char) :
    String.utf8DecodeChar? src i = some c ↔ String.utf8EncodeChar c <+: src.data.toList.drop i := by
  rw [read_iff]
  simp only [scalar_iff]
  simp only [String.utf8EncodeChar]
  split <;> try split <;> try split
  all_goals simp [step, and_assoc, ←exists_and_left, and_left_comm, and_comm, Nat.add_assoc]

/-- A prefix of complete UTF-8 encodings determines the same scalar prefix. -/
theorem prefix_iff (xs ys : List Char) : utf8 xs <+: utf8 ys ↔ xs <+: ys := by
  constructor
  · intro hit
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => have := hit.length_le; simp [encoded_length,Nat.ne_of_gt x.utf8Size_pos] at this
      | cons y ys =>
        let bytes : ByteArray := ⟨(utf8 (y::ys)).toArray⟩
        have a : String.utf8EncodeChar x <+: utf8 (y::ys) :=
          (List.prefix_append _ (utf8 xs)).trans hit
        have b : String.utf8EncodeChar y <+: utf8 (y::ys) := List.prefix_append _ _
        have same : x = y := Option.some.inj <|
          ((UTF8.decodeChar_iff bytes 0 x).mpr a).symm.trans ((UTF8.decodeChar_iff bytes 0 y).mpr b)
        subst y
        obtain ⟨rest,h⟩ := hit
        exact List.cons_prefix_cons.mpr ⟨rfl,ih _ ⟨rest,by simpa [utf8,List.append_assoc] using h⟩⟩
  · rintro ⟨zs,rfl⟩;simp [utf8]

end ViveProofs.Text.UTF8
