-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Comments
import ViveProofs.CoreSyntax.Comments.Joined
import ViveProofs.CoreSyntax.File.Index

/-! The prepass visibility of a physical source row. An active Surface
    region groups maximal lexical spans through the next exposed LF.
    Every additional row in that group begins within a block comment.
    The region selector preserves the physical ordinals. -/
namespace ViveProofs.CoreSyntax.Comments
open Vive.Source.Comments (Region State plan step hidden inspect)
open Vive.Source.Rows (Row)
open Vive.Surface.Lexer (continued mayOpenBlock LineInfo lineInfo)
open Text (Suffix window width)
open File (Document Authored)

private theorem rowWindow (h : Authored text r) :
    window text r.slice.startPos.byteIdx r.slice.toString.toList = r.slice := by
  unfold window
  have end_ : r.slice.stopPos.byteIdx = r.slice.startPos.byteIdx + width r.slice.toString.toList := h.width
  rw [←end_,←h.source]

def Group (text : String) (r : Row) (n : Nat) :=
  let start := r.slice.startPos.byteIdx
  let part := r.slice.toString.toList
  ∃ after, Suffix text start (part ++ after) ∧ Extra part after n

theorem group_iff (h : Authored text r) : Group text r n ↔ continued r.slice = n := by
  have eq := rowWindow h
  constructor
  · rintro ⟨_,s,span⟩
    rw [←eq]
    exact (continued_iff s).mpr span
  · intro got
    obtain ⟨tail,s⟩ := h.spelling
    exact ⟨tail,s,(continued_iff s).mp (by rwa [eq])⟩

def Observed (text : String) (r : Row) (table : Bool) (info : LineInfo) :=
  let start := r.slice.startPos.byteIdx
  let part := r.slice.toString.toList
  ∃ after, Suffix text start (part ++ after) ∧ Summary part after start table info

theorem observed_iff (h : Authored text r) : Observed text r table info ↔ lineInfo r.slice table = info := by
  have eq := rowWindow h
  constructor
  · rintro ⟨_,s,span⟩
    rw [←eq]
    exact (lineInfo_iff s).mpr span
  · intro got
    obtain ⟨tail,s⟩ := h.spelling
    exact ⟨tail,s,(lineInfo_iff s).mp (by rwa [eq])⟩

def Covered (text : String) (number : Nat) (reg : Region) (pending : Nat) : List Row → Prop
  | [] => False
  | r::rows =>
    if pending > 0 then r.number = number ∨ Covered text number reg (pending-1) rows
    else if (plan reg r).scan then
      ∃ info, Observed text r (plan reg r).region.table info ∧
        Covered text number ((plan reg r).region.after info) info.count rows
    else Covered text number (plan reg r).region 0 rows

private theorem accumulated (auth : ∀ row ∈ rows, Authored text row) (s : State) :
    ((rows : List Row).foldl step s).hidden.contains n ↔ s.hidden.contains n ∨ Covered text n s.region s.remaining rows := by
  induction rows generalizing s with
  | nil => simp [Covered]
  | cons r rows ih =>
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp auth
    rw [List.foldl_cons,ih tail,Covered,step]
    by_cases active : s.remaining > 0
    · simp [active,Std.HashSet.contains_insert,or_assoc,or_left_comm,or_comm]
    · have empty : s.remaining = 0 := by omega
      cases h : (plan s.region r).scan <;> simp [empty,h,observed_iff pos]

def Masked (text : String) (n : Nat) := Opener text.toList ∧
  ∃ rows stop, Document text rows stop ∧ Covered text n .core 0 rows

theorem hidden_iff (text : String) : (hidden text).contains n ↔ Masked text n := by
  have has := opener_iff text
  unfold hidden Vive.Source.Comments.inspect Masked
  by_cases open_ : mayOpenBlock text 0 text.utf8ByteSize
  · rw [if_pos open_,←Array.foldl_toList]
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    have all := File.Stream.authored doc (Suffix.start text)
    rw [doc.all,accumulated all]
    simp only [has.mp open_,true_and]
    constructor
    · rintro (hit | seen)
      · simp at hit
      · exact ⟨rows,stop,doc,seen⟩
    · rintro ⟨rs,_,doc',seen⟩
      exact .inr (doc'.all.symm.trans doc.all ▸ seen)
  · simp only [if_neg open_,mt has.mpr open_,false_and]; simp

theorem Covered.member (m : Covered text n reg pending rows) : ∃ r ∈ rows, r.number = n := by
  induction rows generalizing reg pending with
  | nil => contradiction
  | cons r rows ih =>
    have lift {reg p} (h : Covered text n reg p rows) : ∃ row ∈ r::rows, row.number = n := by
      obtain ⟨_,mem,num⟩ := ih h
      exact ⟨_,List.mem_cons_of_mem _ mem,num⟩
    rw [Covered] at m
    split at m
    · rcases m with hit | later
      · exact ⟨r,by simp,hit⟩
      · exact lift later
    · split at m
      · obtain ⟨_,_,later⟩ := m; exact lift later
      · exact lift m

end ViveProofs.CoreSyntax.Comments
