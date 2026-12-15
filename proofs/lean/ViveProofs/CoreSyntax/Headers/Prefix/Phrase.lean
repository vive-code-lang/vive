-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Prefix.Word
import ViveProofs.CoreSyntax.File.Location

/-! Consecutive keywords in a physical header are separated by
    maximal whitespace runs. This applies to the original source
    window and to a separately retained copy of the same row. -/
namespace ViveProofs.CoreSyntax.Headers.Prefix
open Vive.Source.RowHead (after? begins)
open Vive.Source.Bodies (logicalHead)
open Vive.Source.Headers (Head)
open Vive.Surface.Lexer (byteAt)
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

private theorem atByte {row : Substring} (hit : after? row key = some rest) (h : i < key.utf8ByteSize) :
    byteAt row.str (row.startPos.byteIdx+i) = byteAt key i := by
  unfold after? Vive.Source.RowHead.dropPrefix? at hit
  dsimp only at hit
  split at hit
  · rename_i both
    obtain ⟨stop,same⟩ := matched.mp (Bool.and_eq_true_iff.mp both).2
    have live : row.startPos.byteIdx+i < row.str.utf8ByteSize := by omega
    simpa [byteAt,h,live] using same i h
  · contradiction

/-- Visibility, policy and their worker keywords differ at the second byte. -/
private abbrev Apart (p key : String) :=
  1 < p.utf8ByteSize ∧ 1 < key.utf8ByteSize ∧ byteAt p 1 ≠ byteAt key 1

private theorem exclusive (apart : Apart p key) (h : after? row p = some more) :
    after? row key = none := by
  cases e : after? row key
  · rfl
  · exact (apart.2.2 ((atByte h apart.1).symm.trans (atByte e apart.2.1))).elim

private theorem direct (row : Substring) (key : String) (diff : Apart "pub" key) :
    (after? (Vive.Source.RowHead.bare row) key).isSome =
      (begins row [key] || begins row ["pub",key]) := by
  cases e : after? row "pub"
  · simp [Vive.Source.RowHead.bare,e,begins,Option.any,Option.isSome]
  · simp [Vive.Source.RowHead.bare,e,exclusive diff e,begins,Option.any,Option.isSome]

private theorem callable (row : Substring) (key : String) (diff : Apart "pub" key ∧ Apart "policy" key) :
    (after? (Vive.Source.Headers.Head.read row).worker key).isSome =
      (begins row [key] || begins row ["pub",key] || begins row ["pub","policy",key]) := by
  unfold Vive.Source.Headers.Head.read
  cases e : after? row "pub" with
  | none => simp [e,begins,Option.any,Option.isSome]
  | some rest =>
    cases p : after? rest "policy"
    · simp [e,p,exclusive diff.1 e,begins,Option.any,Option.isSome]
    · simp [e,p,exclusive diff.1 e,exclusive diff.2 p,begins,Option.any,Option.isSome]

theorem codes (row : Substring) :
    (after? (Vive.Source.RowHead.bare row) "codes").isSome = (begins row ["codes"] || begins row ["pub","codes"]) :=
  direct row "codes" (by decide +kernel)

theorem logical_iff (h : Authored text row) : logicalHead row.slice ↔ Logical row.slice.toString.toList := by
  have tokens : Vive.Source.lineTokens row.slice = Vive.Source.tokens row.slice.toString :=
    (h.words _).mpr ((Unicode.tokens_iff _).mp rfl)
  have fn := callable row.slice "fn" (by decide +kernel)
  have proc := callable row.slice "proc" (by decide +kernel)
  have ext := direct row.slice "extern" (by decide +kernel)
  have src : (Head.read row.slice).source = row.slice := rfl
  have bare : (Head.read row.slice).bare = Vive.Source.RowHead.bare row.slice := rfl
  simp [logicalHead,Head.logical,Head.fn,Head.proc,Head.structured,Head.foreign,src,bare,fn,proc,ext,
    Vive.Source.Bodies.assemblyWords,Logical,row_iff h,tokens,or_assoc,or_left_comm,or_comm]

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
