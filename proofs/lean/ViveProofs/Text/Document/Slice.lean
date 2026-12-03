-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Document.Index

/-! The byte offset of scalar i is the UTF-8 width of the first i
    characters. A slice between two scalar offsets is exactly the
    corresponding portion of the original text. -/

namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

private theorem width_ge (xs : List Char) : xs.length ≤ width xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => have h := x.utf8Size_pos; rw [List.length_cons,width_cons]; omega

private theorem ascii (xs : List Char) (eq : xs.length = width xs) (i : Nat) (inside : i ≤ xs.length) :
    width (xs.take i) = i := by
  have l := width_ge (xs.take i)
  have r := width_ge (xs.drop i)
  have total := width_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at total
  simp only [List.length_take,List.length_drop,Nat.min_eq_left inside] at l r
  omega

private theorem offset (xs : List Char) (pos i : Nat) (bound : i ≤ xs.length) :
    (⟨pos⟩ :: ends pos xs)[i]? = some ⟨pos + width (xs.take i)⟩ := by
  induction xs generalizing pos i with
  | nil => have : i = 0 := by simpa using bound
           subst i; simp [ends]
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ n =>
      have h := ih (pos+c.utf8Size) n (by simpa using bound)
      simpa only [List.getElem?_cons_succ,List.take_succ_cons,ends,width_cons,Nat.add_assoc] using h

theorem Indexed.byteOffset (h : Indexed text d) (inside : i ≤ text.length) :
    d.byteOffset i = ⟨width (text.toList.take i)⟩ := by
  unfold Authoring.Document.byteOffset
  have contents := h.utf8
  by_cases single : text.length = text.utf8ByteSize
  · rw [if_pos single] at contents
    have empty : d.utf8 = #[] := Array.toList_inj.mp contents
    rw [ascii text.toList single i inside]
    simp [empty]
  rw [if_neg single] at contents
  have nonempty : ¬d.utf8.isEmpty := by
    intro empty
    simp [Array.isEmpty_iff.mp empty,offsets] at contents
  rw [if_neg nonempty]
  have hit : d.utf8[i]? = some ⟨width (text.toList.take i)⟩ := by
    rw [← Array.getElem?_toList,contents]
    simpa [offsets] using offset text.toList 0 i inside
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [getElem!_pos d.utf8 i bound,eq]

def fragment (text : String) (start stop : Nat) := String.mk ((text.toList.drop start).take (stop-start))

theorem fragment_of_parts {text : String} (parts : text.toList = pre ++ middle ++ post) :
    fragment text pre.length (pre.length+middle.length) = String.mk middle := by
  unfold fragment
  rw [parts,Nat.add_sub_cancel_left]
  simp [List.append_assoc]

theorem Indexed.extract (h : Indexed text doc) (ordered : i ≤ j) (inside : j ≤ text.length) :
    doc.extractCharacters i j = fragment text i j := by
  let middle := (text.toList.drop i).take (j-i)
  let tail := (text.toList.drop i).drop (j-i)
  have suf : Suffix text (width (text.toList.take i)) (middle ++ tail) :=
    ⟨text.toList.take i, by simp only [middle,tail,List.take_append_drop]; rfl,rfl⟩
  have eq : width (text.toList.take j) = width (text.toList.take i) + width middle := by
    have take := List.take_add (l := text.toList) (i := i) (j := j-i)
    rw [Nat.add_sub_of_le ordered] at take
    rw [take,width_append]
  unfold Authoring.Document.extractCharacters
  rw [h.source, h.byteOffset (Nat.le_trans ordered inside), h.byteOffset inside,eq]
  exact suf.extract

end ViveProofs.Text.Document
