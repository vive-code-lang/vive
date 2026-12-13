-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Prefix.Word
import ViveProofs.CoreSyntax.File.Location

/-! Consecutive keywords in a physical header are separated by
    maximal whitespace runs. This applies to the original source
    window and to a separately retained copy of the same row. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Source.RowHead (after? begins)
open Vive.Source.Bodies (logicalHead functionHead)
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

def Logical (raw : List Char) :=
  (∃ phrase ∈ [["fn"],["pub","fn"],["pub","policy","fn"],["extern"],["pub","extern"],["asm","fn"]],
    Phrase raw phrase) ∨
  ((∃ phrase ∈ [["proc"],["pub","proc"],["pub","policy","proc"]], Phrase raw phrase) ∧
    Vive.Source.structuredSlots (Vive.Source.tokens (String.mk raw)))

private theorem callable (row : Substring) (kind : String) :
    Vive.Source.callableHead row kind =
      (begins row [kind] || begins row ["pub",kind] || begins row ["pub","policy",kind]) := by
  simp only [Vive.Source.callableHead,begins]
  cases after? row "pub" <;> simp [Option.any,Option.isSome,Bool.or_assoc]

theorem logical_iff (h : Authored text row) : logicalHead row.slice ↔ Logical row.slice.toString.toList := by
  have tokens : Vive.Source.lineTokens row.slice = Vive.Source.tokens row.slice.toString :=
    (h.words _).mpr ((Unicode.tokens_iff _).mp rfl)
  simp [logicalHead,functionHead,Vive.Source.Bodies.assemblyWords,Logical,Vive.Source.structuredProc,
    callable,row_iff h,tokens,or_assoc,or_left_comm,or_comm]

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
