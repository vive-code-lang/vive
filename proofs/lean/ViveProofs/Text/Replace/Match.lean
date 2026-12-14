-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! A substring comparison against a complete pattern tests exactly
    the scalar prefix at an aligned UTF-8 cursor. -/
namespace ViveProofs.Text

private theorem prefixWindow (suf : Suffix s i xs) (pat : Suffix t j ys) (room : width ys ≤ width xs) :
    String.substrEq.loop s t ⟨i⟩ ⟨j⟩ ⟨i + width ys⟩ ↔ ∃ rest, xs = ys ++ rest := by
  induction ys generalizing i j xs with
  | nil => rw [String.substrEq.loop.eq_1]; simp
  | cons c ys ih =>
    have up := width_pos (xs := c::ys) (by simp)
    cases xs with
    | nil => rw [width_nil] at room; omega
    | cons x xs =>
      rw [String.substrEq.loop.eq_1,dif_pos (show i < i + width (c::ys) by omega),suf.char,pat.char]
      simp only [Bool.and_eq_true,beq_iff_eq,shift_pos]
      by_cases same : x = c
      · subst x
        have valid : width ys ≤ width xs := by simpa using room
        rw [width_cons,← Nat.add_assoc,ih suf.tail pat.tail valid]
        simp
      · simp [same]

theorem Suffix.substrEq (suf : Suffix s i xs) (pat : String) :
    s.substrEq ⟨i⟩ pat 0 pat.endPos.byteIdx ↔ ∃ rest, xs = pat.toList ++ rest := by
  change (decide (i + width pat.toList ≤ s.utf8ByteSize) &&
    decide (0 + width pat.toList ≤ width pat.toList) &&
    String.substrEq.loop s pat ⟨i⟩ ⟨0⟩ ⟨i + width pat.toList⟩) ↔ _
  rw [suf.size]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.zero_add]
  by_cases room : width pat.toList ≤ width xs
  · rw [prefixWindow suf (Suffix.start pat) room]
    simp [room]
    exact fun _ _ => room
  · constructor
    · rintro ⟨⟨e,_⟩,_⟩; omega
    · rintro ⟨rest,rfl⟩; simp at room

end ViveProofs.Text
