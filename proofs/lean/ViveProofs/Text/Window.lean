-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Trim

/-! Substrings with endpoints at Unicode scalar boundaries. Trimming
    and testing the first scalar preserve the containing source. -/
namespace ViveProofs.Text

def window (s : String) (i : Nat) (xs : List Char) : Substring := ⟨s,⟨i⟩,⟨i + width xs⟩⟩

@[simp] theorem window_empty : (window s i chars).isEmpty ↔ chars = [] := by
  change (i + width chars - i == 0) = true ↔ _
  rw [beq_iff_eq,Nat.add_sub_cancel_left]
  cases chars with
  | nil => simp
  | cons c cs => have := c.utf8Size_pos; simp; omega

theorem Suffix.front_window (h : Suffix s i ((c::xs) ++ ys)) : (window s i (c::xs)).front = c := h.char

theorem Suffix.window_string (h : Suffix s i (xs ++ ys)) : (window s i xs).toString = String.mk xs := h.extract

theorem Suffix.dropWhile_window (h : Suffix s i (xs ++ rest)) (p : Char → Bool) :
    (window s i xs).dropWhile p = window s (i+width (xs.takeWhile p)) (xs.dropWhile p) := by
  have whole := congrArg width (List.takeWhile_append_dropWhile (p := p) (l := xs))
  rw [width_append] at whole
  unfold window Substring.dropWhile
  simp only [h.takeWhile_pos,Nat.add_assoc,whole]

theorem Suffix.afterWhile (h : Suffix s i (xs ++ rest)) (p : Char → Bool) :
    Suffix s (i+width (xs.takeWhile p)) (xs.dropWhile p ++ rest) := by
  apply Suffix.advance
  rwa [←List.append_assoc,List.takeWhile_append_dropWhile]

theorem Suffix.trimLeft_window (h : Suffix s i (xs ++ rest)) :
    (window s i xs).trimLeft = window s (i+width (xs.takeWhile Char.isWhitespace)) (xs.dropWhile Char.isWhitespace) :=
  h.dropWhile_window _

theorem Suffix.trim_window (h : Suffix s i (xs ++ rest)) :
    (window s i xs).trim = window s (i+width (xs.takeWhile Char.isWhitespace)) (strip xs) := by
  change (window s i xs).trimLeft.trimRight = _
  rw [h.trimLeft_window]
  unfold window Substring.trimRight Substring.dropRightWhile
  simp only [(h.afterWhile Char.isWhitespace).takeRightWhile_pos]
  rfl

theorem Suffix.window_trim_empty (h : Suffix s i (xs ++ rest)) : (window s i xs).trim.isEmpty ↔ strip xs = [] := by
  rw [h.trim_window,window_empty]

end ViveProofs.Text
