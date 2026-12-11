-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import ViveProofs.Text.StripPrefix

/-! Recognition of a keyword at the start of a physical source
    window. Its separator is a nonempty maximal whitespace run.
    The next window has the exact remaining source and offset. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Source.RowHead (after?)
open Text (Suffix window width)

def Gap (xs : List Char) := xs.head?.any Char.isWhitespace

def Word (key : String) (raw used tail : List Char) :=
  ∃ rest, raw = key.toList ++ rest ∧ Gap rest ∧ used = key.toList ++ rest.takeWhile Char.isWhitespace ∧
    tail = rest.dropWhile Char.isWhitespace

theorem Word.split (h : Word key raw used tail) : used ++ tail = raw := by
  obtain ⟨_,rfl,_,rfl,rfl⟩ := h
  rw [List.append_assoc,List.takeWhile_append_dropWhile]

theorem Word.after (h : Word key raw used tail) (src : Suffix text at_ (raw++extra)) :
    Suffix text (at_+width used) (tail++extra) := by
  rw [←h.split,List.append_assoc] at src; exact src.advance

private theorem gap (src : Suffix text i (xs++ys)) :
    (!(window text i xs).isEmpty && (window text i xs).front.isWhitespace) ↔ Gap xs := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Text.window_empty]
  cases xs with
  | nil => simp [Gap]
  | cons c cs => rw [src.front_window]; simp [Gap]

private theorem afterWord (src : Suffix text i (xs++extra)) (eq : xs = pre++tail) :
    Suffix text (i+width pre) (tail++extra) := by
  rw [eq,List.append_assoc] at src; exact src.advance

private theorem sameStart {key : String} (src : Suffix text i (raw++extra)) (word : raw = key.toList ++ rest) :
    key.isEmpty || (window text i raw).front == key.front := by
  cases key with
  | mk chars =>
    cases chars with
    | nil => exact Bool.or_eq_true_iff.mpr (.inl rfl)
    | cons c cs =>
      change raw = c :: (cs ++ rest) at word
      subst raw
      rw [src.front_window]
      have front : (String.mk (c::cs)).front = c := (Suffix.start (String.mk (c::cs))).char
      simp [front]

/-- Testing the initial character preserves the exact suffix of any
    physical source window, including an empty keyword. -/
theorem dropPrefix_eq (src : Suffix text i (raw++extra)) :
    Vive.Source.RowHead.dropPrefix? (window text i raw) key = (window text i raw).dropPrefix? key.toSubstring := by
  unfold Vive.Source.RowHead.dropPrefix?
  split
  · rfl
  next mismatch =>
    cases hit : (window text i raw).dropPrefix? key.toSubstring with
    | none => rfl
    | some tail =>
      obtain ⟨_,eq,_⟩ := (src.dropPrefix_window key).mp hit
      exact (mismatch (sameStart src eq)).elim

theorem after_iff (src : Suffix text i (raw++extra)) :
    after? (window text i raw) key = some next_ ↔
      ∃ used tail, Word key raw used tail ∧ next_ = window text (i+width used) tail := by
  classical
  unfold after?
  rw [dropPrefix_eq src]
  simp only [bind,Option.bind_eq_some]
  constructor
  · rintro ⟨right,hit,read⟩
    obtain ⟨rest,eq,rfl⟩ := (src.dropPrefix_window key).mp hit
    have field := afterWord src eq
    simp only [gap field,field.trimLeft_window] at read
    split at read
    next has =>
      cases read
      refine ⟨_,_,⟨rest,eq,has,rfl,rfl⟩,?_⟩
      simp [Nat.add_assoc]
    next => cases read
  · rintro ⟨used,tail,⟨rest,eq,ok,rfl,rfl⟩,rfl⟩
    have field := afterWord src eq
    refine ⟨_,(src.dropPrefix_window key).mpr ⟨rest,eq,rfl⟩,?_⟩
    simp only [(gap field).mpr ok,↓reduceIte,field.trimLeft_window,Text.width_append,Nat.add_assoc]

end ViveProofs.CoreSyntax.Headers.Prefix
