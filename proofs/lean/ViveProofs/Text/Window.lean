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


theorem Suffix.foldl_window (h : Suffix s i (part ++ rest)) (f : α → Char → α) (init : α) :
    (window s i part).foldl f init = part.foldl f init := by
  change String.foldlAux f s ⟨i+width part⟩ ⟨i⟩ init = _
  induction part generalizing i init with
  | nil =>
    rw [String.foldlAux.eq_1,dif_neg (by change ¬ i < i+width [];simp)]
    rfl
  | cons c cs ih =>
    have live : (⟨i⟩ : String.Pos) < ⟨i+width (c::cs)⟩ := by
      change i < i + width (c::cs); have := c.utf8Size_pos; simp; omega
    rw [String.foldlAux.eq_1,dif_pos live,h.char]
    have next : s.next ⟨i⟩ = ⟨i + c.utf8Size⟩ := congrArg String.Pos.mk h.next
    dsimp only; rw [next]
    simpa only [width_cons,Nat.add_assoc,List.foldl_cons] using ih h.tail (f init c)

theorem Suffix.any_window (h : Suffix s i (part ++ rest)) (p : Char → Bool) :
    (window s i part).any p = part.any p := by
  change String.anyAux s ⟨i+width part⟩ p ⟨i⟩ = _
  induction part generalizing i with
  | nil =>
    rw [String.anyAux.eq_1,dif_neg (by change ¬ i < i+width [];simp)]
    rfl
  | cons c cs ih =>
    have live : (⟨i⟩ : String.Pos) < ⟨i+width (c::cs)⟩ := by
      change i < i + width (c::cs); have := c.utf8Size_pos; simp; omega
    rw [String.anyAux.eq_1,dif_pos live,h.char]
    have next : s.next ⟨i⟩ = ⟨i + c.utf8Size⟩ := congrArg String.Pos.mk h.next
    dsimp only; rw [next]
    simp only [width_cons,←Nat.add_assoc,ih h.tail,List.any_cons]
    cases p c <;> rfl

end ViveProofs.Text
