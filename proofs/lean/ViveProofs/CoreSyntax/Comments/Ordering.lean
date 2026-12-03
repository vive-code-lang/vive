-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Inventory
import ViveProofs.CoreSyntax.Comments.Position

/-! A scan that crossed k additional rows leaves the next k starts
    hidden. The next visible start therefore follows all the byte
    intervals already emitted. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (width)
open Vive.Source.Comments (plan)
open Vive.Surface.Lexer (BlockRange)

def ValidRanges (s : String) (start : Nat) (ranges : List BlockRange) :=
  Ordered start s.utf8ByteSize ranges ∧ ∀ r ∈ ranges, Occurs s r

private def Limit (text : String) (pos next_ : Nat) := pos = 0 ∨ ∃ n, n < next_ ∧ Point text pos n

private theorem Limit.within (h : Limit text pos n) : pos ≤ text.utf8ByteSize := by
  rcases h with rfl | ⟨_,_,p⟩
  · exact Nat.zero_le _
  · exact p.within

private theorem Limit.before (h : Limit text pos next_) (p : Point text start next_) : pos ≤ start := by
  rcases h with rfl | ⟨_,earlier,prev⟩
  · exact Nat.zero_le _
  · exact prev.before p earlier

private theorem Limit.later (h : Limit text pos n) (at_ : n ≤ m) : Limit text pos m := by
  rcases h with h | ⟨k,lt,p⟩
  · exact .inl h
  · exact .inr ⟨k,Nat.lt_of_lt_of_le lt at_,p⟩

private theorem recorded (h : Recorded text reg count rows ranges)
    (pos : Positions text n rows) (before : Limit text start (n+count)) : ValidRanges text start ranges := by
  induction h generalizing n start with
  | done => exact ⟨before.within,by simp⟩
  | covered _ ih => exact ih pos.2 (before.later (by omega))
  | outside _ _ ih => exact ih pos.2 (before.later (by omega))
  | @seen reg row info rows tail on read rest ih =>
    obtain ⟨used,rem,src,count,order,valid⟩ := read.ranges
    have start_ := pos.1
    have end_ := start_.advance src
    have next_ : Limit text (row.slice.startPos.byteIdx + width used) (n+1+info.count) :=
      .inr ⟨_,by omega,end_⟩
    obtain ⟨remaining,after_⟩ := ih pos.2 next_
    have earlier := before.before start_
    unfold kept
    split
    · exact ⟨(order.earlier earlier).append remaining,List.forall_mem_append.mpr ⟨valid,after_⟩⟩
    · exact ⟨remaining.earlier (by omega),after_⟩

theorem Inventory.valid (h : Inventory text spans) : ValidRanges text 0 spans := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,_,doc,found⟩
  · exact ⟨Nat.zero_le _,by simp⟩
  · exact recorded found (positioned doc) (.inl rfl)

theorem intervals (text : String) : ValidRanges text 0 (Vive.Source.Comments.inspect text).blocks.toList :=
  (inventory_iff.mp rfl).valid

end ViveProofs.CoreSyntax.Comments
