-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.UTF8.Scalar

/-! The UTF-8 validation and decoding operations used by Vive's regular
    source loader. Their logical definitions accept precisely concatenations
    of canonical scalar encodings. The corresponding Lean runtime externs
    and the file read are outside the kernel model. -/
namespace ViveProofs.Text.UTF8

/-- A sequence of canonical scalar encodings, including embedded zeroes. -/
inductive Encodes : List UInt8 → List Char → Prop
  | empty : Encodes [] []
  | next (value : Scalar bytes c) (tail : Encodes rest cs) : Encodes (bytes ++ rest) (c :: cs)

theorem encodes_iff : Encodes bs cs ↔ bs = cs.flatMap String.utf8EncodeChar := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | next v _ ih => rw [List.flatMap_cons, scalar_iff.mp v, ih]
  · rintro rfl
    induction cs with
    | nil => exact .empty
    | cons _ _ ih => exact .next (scalar_iff.mpr rfl) ih

private theorem rest_eq (eq : src.data.toList.drop i = String.utf8EncodeChar c ++ rest) :
    (src : ByteArray).data.toList.drop (i + c.utf8Size) = rest := by
  rw [←List.drop_drop, eq, ←String.length_utf8EncodeChar, List.drop_left]

private theorem encodes_of_valid (src : ByteArray) (i : Nat) (ok : String.validateUTF8.loop src i = some ()) :
    ∃ cs, Encodes (src.data.toList.drop i) cs := by
  rw [String.validateUTF8.loop] at ok
  split at ok
  · obtain ⟨c, seen, more⟩ := Option.bind_eq_some.mp ok
    obtain ⟨rest, eq⟩ := (decodeChar_iff src i c).mp seen
    obtain ⟨cs, tail⟩ := encodes_of_valid src (i + c.utf8Size) more
    rw [rest_eq eq.symm] at tail
    rw [←eq]
    exact ⟨_, .next (scalar_iff.mpr rfl) tail⟩
  · rename_i off
    rw [List.drop_eq_nil_iff.mpr (show src.size ≤ i by omega)]
    exact ⟨[], .empty⟩
termination_by src.size - i
decreasing_by have := c.utf8Size_pos; omega

/-- The validator and reader make the same steps across the remaining
    bytes, including when decoding begins at a nonzero offset. -/
theorem Encodes.loops (src : ByteArray) (i : Nat) (h : Encodes (src.data.toList.drop i) cs) (acc : String) :
    String.validateUTF8.loop src i = some () ∧
    String.fromUTF8.loop src i acc = String.mk (acc.toList ++ cs) := by
  rw [encodes_iff] at h
  induction cs generalizing i acc with
  | nil =>
    have off : ¬ i < src.size := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)
    rw [String.validateUTF8.loop, if_neg off, String.fromUTF8.loop, if_neg off]
    exact ⟨rfl, by simp⟩
  | cons c cs ih =>
    rw [List.flatMap_cons] at h
    have seen := (decodeChar_iff src i c).mpr ⟨_, h.symm⟩
    have live : i < src.size := by
      have eq := congrArg List.length h
      simp only [List.length_drop, List.length_append, String.length_utf8EncodeChar] at eq
      change i < src.data.toList.length
      have := c.utf8Size_pos
      omega
    obtain ⟨val, read⟩ := ih _ (rest_eq h) (acc.push c)
    constructor
    · rw [String.validateUTF8.loop, if_pos live, seen]
      exact val
    · rw [String.fromUTF8.loop, if_pos live, seen, Option.getD_some, read]
      simp [String.push, String.toList, List.append_assoc]

theorem validate_iff (data : ByteArray) : String.validateUTF8 data ↔ ∃ cs, Encodes data.data.toList cs := by
  rw [String.validateUTF8, Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, ok⟩
    exact encodes_of_valid data 0 ok
  · rintro ⟨cs, valid⟩
    exact ⟨(), (valid.loops data 0 "").1⟩

/-- The production source reader recovers exactly the prescribed scalars
    and preserves their order without normalization. -/
theorem read_iff (data : ByteArray) (text : String) :
    String.fromUTF8? data = some text ↔ Encodes data.data.toList text.toList := by
  constructor
  · intro hit
    unfold String.fromUTF8? at hit
    split at hit
    · rename_i yes
      obtain ⟨cs, h⟩ := (validate_iff data).mp yes
      rw [String.fromUTF8, (h.loops data 0 "").2] at hit
      cases Option.some.inj hit
      exact h
    · contradiction
  · intro valid
    have yes := (validate_iff data).mpr ⟨_, valid⟩
    rw [String.fromUTF8?, dif_pos yes, String.fromUTF8, (valid.loops data 0 "").2]
    rfl

/-- Canonical encoding is the two-sided inverse of successful decoding. -/
theorem fromUTF8_iff : String.fromUTF8? data = some text ↔ text.toUTF8 = data := by
  rw [read_iff, encodes_iff]
  cases data
  simp [String.toUTF8, ←Array.toList_inj, eq_comm]

@[simp] theorem roundtrip (text : String) : String.fromUTF8? text.toUTF8 = some text := fromUTF8_iff.mpr rfl

theorem reject_iff : String.fromUTF8? data = none ↔ ¬∃ cs, Encodes data.data.toList cs := by
  rw [←validate_iff]
  unfold String.fromUTF8?
  split <;> simp_all

end ViveProofs.Text.UTF8
