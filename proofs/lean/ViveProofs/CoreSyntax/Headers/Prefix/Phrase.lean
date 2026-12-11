-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Prefix.Word
import ViveProofs.CoreSyntax.File.Location

/-! Consecutive keywords in a physical header are separated by
    maximal whitespace runs. This applies to the original source
    window and to a separately retained copy of the same row. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Source.RowHead (after? begins)
open Vive.Source.Bodies (logicalHead functionHead privateHead shortHead namePart implicitName)
open Text (Suffix window width)
open File (Authored)

def Phrase (raw : List Char) : List String → Prop
  | [] => True
  | key::rest => ∃ used tail, Word key raw used tail ∧ Phrase tail rest

theorem begins_iff (src : Suffix text i (raw++more)) : begins (window text i raw) words ↔ Phrase raw words := by
  induction words generalizing raw i with
  | nil => simp [begins,Phrase]
  | cons word words ih =>
    rw [begins,Phrase]
    constructor
    · intro hit
      cases found : after? (window text i raw) word with
      | none => rw [found] at hit; contradiction
      | some s =>
        obtain ⟨u,v,cut,rfl⟩ := (after_iff src).mp found
        rw [found] at hit
        exact ⟨u,v,cut,(ih (cut.after src)).mp hit⟩
    · rintro ⟨u,v,cut,tail⟩
      rw [(after_iff src).mpr ⟨_,_,cut,rfl⟩]
      exact (ih (cut.after src)).mpr tail

theorem row_iff (h : Authored text row) : begins row.slice words ↔ Phrase row.slice.toString.toList words := by
  obtain ⟨_,src⟩ := h.spelling
  have eq := begins_iff (words:=words) src
  rwa [h.window] at eq

theorem copied (row : String) : begins row.toSubstring words ↔ Phrase row.toList words := by
  have src : Suffix row 0 (row.toList ++ []) := by simpa using Suffix.start row
  have sub : window row 0 row.toList = row.toSubstring := by unfold window String.toSubstring; rw [Nat.zero_add]; rfl
  rw [←sub,begins_iff src]

def Short (raw : List Char) := ∃ used tail, Word "private" raw used tail ∧ implicitName (String.mk (tail.takeWhile namePart))

private theorem name (src : Suffix text i (raw++more)) :
    ((window text i raw).takeWhile namePart).toString = String.mk (raw.takeWhile namePart) := by
  unfold Substring.takeWhile Substring.toString window
  simp only [src.takeWhile_pos]
  have part : Suffix text i (raw.takeWhile namePart ++ (raw.dropWhile namePart ++ more)) := by
    rwa [←List.append_assoc,List.takeWhile_append_dropWhile]
  exact part.extract

private theorem short_iff (src : Suffix text i (raw++more)) : shortHead (window text i raw) ↔ Short raw := by
  unfold shortHead Short
  constructor
  · intro hit
    cases found : after? (window text i raw) "private" with
    | none => rw [found] at hit; contradiction
    | some s =>
      obtain ⟨u,v,cut,rfl⟩ := (after_iff src).mp found
      rw [found] at hit
      exact ⟨u,v,cut,by simpa [name (cut.after src)] using hit⟩
  · rintro ⟨u,v,cut,tail⟩
    rw [(after_iff src).mpr ⟨_,_,cut,rfl⟩]
    simpa [name (cut.after src)] using tail

def Logical (raw : List Char) :=
  (∃ phrase ∈ [["fn"],["pub","fn"],["private","fn"],["policy","fn"],["extern"],["pub","extern"],["private","asm","fn"]], Phrase raw phrase) ∨ Short raw

theorem logical_iff (h : Authored text row) : logicalHead row.slice ↔ Logical row.slice.toString.toList := by
  obtain ⟨_,src⟩ := h.spelling
  have eq := short_iff src
  rw [h.window] at eq
  simp [logicalHead,functionHead,privateHead,Vive.Source.Bodies.assemblyWords,Logical,row_iff h,eq,or_assoc,or_left_comm,or_comm]

theorem keyword_iff : Phrase raw [key] ↔ ∃ c rest, raw = key.toList ++ c :: rest ∧ c.isWhitespace := by
  simp only [Phrase,Word,and_true]
  constructor
  · rintro ⟨_,_,rest,eq,space,_⟩
    cases rest with
    | nil => contradiction
    | cons c cs => exact ⟨c,cs,eq,space⟩
  · rintro ⟨c,cs,eq,space⟩
    exact ⟨_,_,c::cs,eq,space,rfl,rfl⟩

end ViveProofs.CoreSyntax.Headers.Prefix
