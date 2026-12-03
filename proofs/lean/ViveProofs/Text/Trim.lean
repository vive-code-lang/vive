-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Suffix

/-! Traversing a prefix or suffix by a character predicate. The source
    reader uses these operations at a type's opening delimiter and
    around argument spellings. All offsets here count UTF-8 bytes. -/
namespace ViveProofs.Text
open Substring (takeWhileAux takeRightWhileAux)

theorem Suffix.takeWhile_pos (h : Suffix s i (xs ++ rest)) (p : Char → Bool) :
    takeWhileAux s ⟨i + width xs⟩ p ⟨i⟩ = ⟨i + width (xs.takeWhile p)⟩ := by
  induction xs generalizing i with
  | nil => rw [takeWhileAux]; simp
  | cons c xs ih =>
    rw [List.cons_append] at h
    have inside : i < i + width (c :: xs) := by have := c.utf8Size_pos; simp; omega
    change (⟨i⟩ : String.Pos) < ⟨i + width (c :: xs)⟩ at inside
    rw [takeWhileAux,dif_pos inside,h.char]
    cases hit : p c
    · simp [hit]
    · simp only [if_true,String.next,h.char,shift_pos,width_cons,←Nat.add_assoc,ih h.tail]
      simp [hit,Nat.add_assoc]

def dropEnd (p : Char → Bool) (xs : List Char) := (xs.reverse.dropWhile p).reverse

theorem Suffix.takeRightWhile_pos (h : Suffix s i (xs ++ rest)) (p : Char → Bool) :
    takeRightWhileAux s ⟨i⟩ p ⟨i + width xs⟩ = ⟨i + width (dropEnd p xs)⟩ := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨ys,c,last_⟩
  · rw [takeRightWhileAux]; simp [dropEnd]
  · rw [List.concat_eq_append] at last_
    subst xs
    rw [List.append_assoc,List.singleton_append] at h
    have last := h.advance
    have inside : i < i + width (ys ++ [c]) := by have := c.utf8Size_pos; simp; omega
    change (⟨i⟩ : String.Pos) < ⟨i + width (ys ++ [c])⟩ at inside
    rw [takeRightWhileAux,dif_pos inside]
    simp only [width_append,width_cons,width_nil,Nat.add_zero,←Nat.add_assoc,last.prev,last.char]
    cases hit : p c
    · simp [dropEnd,hit,Nat.add_assoc]
    · rw [h.takeRightWhile_pos]; simp [dropEnd,hit]
termination_by xs.length
decreasing_by simp [last_,List.concat_eq_append]

private theorem start_end (s : String) : Suffix s 0 (s.toList ++ []) := by simpa using Suffix.start s

private theorem prefix_ (s : String) (p : Char → Bool) :
    takeWhileAux s s.endPos p ⟨0⟩ = ⟨width (s.toList.takeWhile p)⟩ := by
  change takeWhileAux s ⟨width s.toList⟩ p ⟨0⟩ = _
  simpa using (start_end s).takeWhile_pos p

private theorem suffix_ (s : String) (p : Char → Bool) :
    Suffix s 0 (s.toList.takeWhile p ++ s.toList.dropWhile p) := by simpa using Suffix.start s

theorem takeWhile (s : String) (p : Char → Bool) :
    s.takeWhile p = String.mk (s.toList.takeWhile p) := by
  change s.extract ⟨0⟩ (takeWhileAux s s.endPos p ⟨0⟩) = _
  rw [prefix_]
  simpa using (suffix_ s p).extract

theorem dropWhile (s : String) (p : Char → Bool) :
    s.dropWhile p = String.mk (s.toList.dropWhile p) := by
  change s.extract (takeWhileAux s s.endPos p ⟨0⟩) s.endPos = _
  rw [prefix_]
  have h : Suffix s (width (s.toList.takeWhile p)) (s.toList.dropWhile p ++ []) := by
    simpa using (suffix_ s p).advance
  have last := h.size
  rw [List.append_nil] at last
  rw [String.endPos,last,h.extract]

theorem dropEnd_append (p : Char → Bool) (xs : List Char) :
    dropEnd p xs ++ (xs.reverse.takeWhile p).reverse = xs := by
  unfold dropEnd
  rw [←List.reverse_append,List.takeWhile_append_dropWhile,List.reverse_reverse]

private theorem Suffix.extract_end (h : Suffix s i xs) (p : Char → Bool) :
    s.extract ⟨i⟩ (takeRightWhileAux s ⟨i⟩ p s.endPos) = String.mk (dropEnd p xs) := by
  have all : Suffix s i (xs ++ []) := by simpa
  have prefix_ : Suffix s i (dropEnd p xs ++ (xs.reverse.takeWhile p).reverse) := by rw [dropEnd_append]; exact h
  rw [String.endPos,h.size,all.takeRightWhile_pos,prefix_.extract]

theorem dropRightWhile (s : String) (p : Char → Bool) :
    s.dropRightWhile p = String.mk (dropEnd p s.toList) := (Suffix.start s).extract_end p

theorem trimLeft (s : String) :
    s.trimLeft = String.mk (s.toList.dropWhile Char.isWhitespace) := dropWhile s _

theorem trimRight (s : String) :
    s.trimRight = String.mk (dropEnd Char.isWhitespace s.toList) := dropRightWhile s _

def strip (xs : List Char) := dropEnd Char.isWhitespace (xs.dropWhile Char.isWhitespace)

theorem trim (s : String) : s.trim = String.mk (strip s.toList) := by
  let first := takeWhileAux s s.endPos Char.isWhitespace ⟨0⟩
  change s.extract first (takeRightWhileAux s first Char.isWhitespace s.endPos) = _
  dsimp only [first]
  rw [prefix_]
  have h := (suffix_ s Char.isWhitespace).advance
  simp only [Nat.zero_add] at h
  exact h.extract_end _

theorem strip_length (xs : List Char) : (strip xs).length ≤ xs.length := by
  have e := congrArg List.length (dropEnd_append Char.isWhitespace (xs.dropWhile Char.isWhitespace))
  have d := congrArg List.length (List.takeWhile_append_dropWhile (p := Char.isWhitespace) (l := xs))
  simp only [List.length_append] at e d
  unfold strip
  omega

end ViveProofs.Text
