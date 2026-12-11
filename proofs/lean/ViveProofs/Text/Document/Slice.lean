-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Document.Index

/-! The byte offset of scalar i is the UTF-8 width of the first i
    characters. A slice between two scalar offsets is exactly the
    corresponding portion of the original text. -/

namespace ViveProofs.Text.Document

open Vive.Surface
open Authoring (Document)

theorem Indexed.byteOffset (h : Indexed text d) (inside : i ≤ text.length) :
    d.byteOffset i = ⟨width (text.toList.take i)⟩ := by
  have table := h.wide
  rw [←List.take_append_drop i text.toList] at table
  have point := Coordinates.boundary .scalar table
  have len : (text.toList.take i).length = i := by
    simpa [List.length_take] using Nat.min_eq_left inside
  simp only [Coordinates.count,len] at point
  simp only [Authoring.Document.byteOffset,point]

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
