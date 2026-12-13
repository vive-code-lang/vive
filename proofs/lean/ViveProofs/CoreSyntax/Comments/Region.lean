-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments
import ViveProofs.CoreSyntax.Comments.Joined
import ViveProofs.CoreSyntax.File.Index

/-! Relate the lexer’s observation of a physical row to the scalars
    from its opening column through the next exposed line break. -/
namespace ViveProofs.CoreSyntax.Comments
open Vive.Source.Rows (Row)
open Vive.Surface.Lexer (continued LineInfo lineInfo)
open Text (Suffix)
open File (Authored)

def Group (text : String) (r : Row) (n : Nat) :=
  let start := r.slice.startPos.byteIdx
  let part := r.slice.toString.toList
  ∃ after, Suffix text start (part ++ after) ∧ Extra part after n

theorem group_iff (h : Authored text r) : Group text r n ↔ continued r.slice = n := by
  have eq := h.window
  constructor
  · rintro ⟨_,s,span⟩
    rw [←eq]
    exact (continued_iff s).mpr span
  · intro got
    obtain ⟨tail,s⟩ := h.spelling
    exact ⟨tail,s,(continued_iff s).mp (by rwa [eq])⟩

def Observed (text : String) (r : Row) (info : LineInfo) :=
  let start := r.slice.startPos.byteIdx
  let part := r.slice.toString.toList
  ∃ after, Suffix text start (part ++ after) ∧ Summary part after start info

theorem observed_iff (h : Authored text r) : Observed text r info ↔ (lineInfo r.slice r.number).toOption.getD {} = info := by
  have eq := h.window
  constructor
  · rintro ⟨_,s,span⟩
    rw [←eq]
    exact (lineInfo_iff s).mpr span
  · intro got
    obtain ⟨tail,s⟩ := h.spelling
    exact ⟨tail,s,(lineInfo_iff s).mp (by rwa [eq])⟩

end ViveProofs.CoreSyntax.Comments
