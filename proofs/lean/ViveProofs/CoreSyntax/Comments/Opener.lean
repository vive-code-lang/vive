-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer.Lines
import ViveProofs.Grammar.Lexer.Ascii
import ViveProofs.Text.Encoding

/-! The byte search guarding multiline comment inspection. Both
    delimiter bytes are ASCII, so a match lies at two complete
    scalar positions in the tested interval. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (Suffix width)
open Vive.Surface.Lexer (byteAt ascii mayOpenBlock)

inductive Opener : List Char → Prop where
  | here : Opener ('/' :: '*' :: after)
  | skip (h : Opener cs) : Opener (c :: cs)

private abbrev pair := Vive.Surface.Lexer.opensBlock
private def Bytes (s : String) (pos stop : Nat) := ∃ j, pos ≤ j ∧ j+1 < stop ∧ pair s j

private theorem skipped (miss : ¬pair s pos) : Bytes s pos stop ↔ Bytes s (pos+1) stop := by
  constructor
  · rintro ⟨j,lo,hi,ok⟩
    have ne : j ≠ pos := fun h => miss (h ▸ ok)
    exact ⟨j,by omega,hi,ok⟩
  · rintro ⟨j,lo,hi,ok⟩; exact ⟨j,by omega,hi,ok⟩

private theorem scan (pos : Nat) (bound : stop ≤ s.utf8ByteSize) :
    mayOpenBlock.scan s (pos+1) stop bound ↔ Bytes s pos stop := by
  rw [mayOpenBlock.scan]
  by_cases inside : pos+1 < stop
  · rw [dif_pos inside]
    have at_ (i : Nat) (h : i < s.utf8ByteSize) : s.getUtf8Byte i h = byteAt s i := by
      simp [byteAt,h]
    simp only [at_,Nat.add_sub_cancel]
    rw [Bool.and_comm]
    change (if pair s pos then true else _) = true ↔ _
    by_cases hit : pair s pos
    · rw [if_pos hit]; exact ⟨fun _ => ⟨pos,Nat.le_refl _,inside,hit⟩,fun _ => rfl⟩
    rw [if_neg hit,skipped hit]
    split
    · exact scan (pos+1) bound
    · rename_i other
      have miss : ¬pair s (pos+1) := fun h => other (Bool.and_eq_true_iff.mp h).1
      rw [skipped miss]
      exact scan (pos+2) bound
  · rw [dif_neg inside]
    constructor
    · intro bad; cases bad
    · rintro ⟨_,lo,hi,_⟩; omega
termination_by stop-pos

private theorem byte_search (pos : Nat) : mayOpenBlock s pos stop ↔ Bytes s pos stop := by
  rw [mayOpenBlock,scan]
  constructor
  · rintro ⟨j,lo,hi,hit⟩; exact ⟨j,lo,by omega,hit⟩
  · rintro ⟨j,lo,hi,hit⟩
    by_cases inside : j+1 < s.utf8ByteSize
    · exact ⟨j,lo,by omega,hit⟩
    have star := (Bool.and_eq_true_iff.mp hit).2
    simp [byteAt,inside,ascii] at star

theorem pair_at (h : Suffix s i (c :: cs)) : pair s i ↔ c = '/' ∧ cs.head? = some '*' := by
  rw [pair,Vive.Surface.Lexer.opensBlock,h.byte]
  exact h.pair_eq (by decide) (by decide) (by decide)

private theorem beyond (h : Suffix s i (c :: cs)) (later : i < j) (m : pair s j) : i+c.utf8Size ≤ j := by
  by_cases done : i+c.utf8Size ≤ j
  · exact done
  have at_ : j - i < c.utf8Size := by omega
  have wide := (h.interior at_ (by omega)).1
  have valid := h.bound at_
  have hit : byteAt s (i+(j-i)) = ascii '/' := by
    rw [Nat.add_sub_of_le (by omega : i ≤ j)]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp m).1
  rw [byteAt,dif_pos valid] at hit
  rw [hit] at wide
  contradiction

private theorem detected (h : Suffix s i (xs ++ rest)) (found : Bytes s i (i + width xs)) : Opener xs := by
  induction xs generalizing i with
  | nil => obtain ⟨_,a,b,_⟩ := found; simp only [Text.width_nil] at b; omega
  | cons c xs ih =>
    obtain ⟨j,lo,hi,hit⟩ := found
    by_cases first : j = i
    · subst j
      obtain ⟨rfl,next⟩ := (pair_at h).mp hit
      cases xs with
      | nil => exact (Nat.lt_irrefl _ hi).elim
      | cons x xs => cases Option.some.inj next; exact .here
    · have small := beyond h (by omega) hit
      exact .skip (ih h.tail ⟨j,small,by simpa [Nat.add_assoc] using hi,hit⟩)

private theorem present (h : Opener xs) (start : Suffix s i (xs ++ rest)) : Bytes s i (i + width xs) := by
  induction h generalizing i with
  | here =>
    refine ⟨i,Nat.le_refl _,?_,(pair_at start).mpr ⟨rfl,rfl⟩⟩
    rw [Text.width_cons,Text.width_cons]
    have := '/'.utf8Size_pos
    have := '*'.utf8Size_pos
    omega
  | skip _ ih =>
    obtain ⟨j,lo,hi,eq⟩ := ih start.tail
    exact ⟨j,by omega,by simpa [Nat.add_assoc] using hi,eq⟩

theorem mayOpenBlock_iff (h : Suffix s i (part ++ rest)) : mayOpenBlock s i (i + width part) ↔ Opener part := by
  rw [byte_search]
  exact ⟨detected h,fun m => present m h⟩

theorem opener_iff (text : String) : mayOpenBlock text 0 text.utf8ByteSize ↔ Opener text.toList := by
  have h : Suffix text 0 (text.toList ++ []) := by simpa using Suffix.start text
  have := mayOpenBlock_iff h
  rw [Nat.zero_add] at this
  exact this

end ViveProofs.CoreSyntax.Comments
