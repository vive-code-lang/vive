-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Region

/-! Every recorded interval covers one complete lexical block
    comment. A row inspection records ordered intervals within the
    scalar prefix it consumed, with the exact count of crossed LFs. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (Suffix width)
open Grammar.Lexer (select Longest Block)
open Vive.Surface.Lexer (BlockRange LineInfo)

def Occurs (s : String) (span : BlockRange) :=
  ∃ piece rest, Suffix s span.first (piece ++ rest) ∧ Longest Block (piece ++ rest) piece rest ∧
    piece ≠ [] ∧ span.stop = span.first + width piece

def Ordered (lo hi : Nat) : List BlockRange → Prop
  | [] => lo ≤ hi
  | r::rs => lo ≤ r.first ∧ r.first ≤ r.stop ∧ Ordered r.stop hi rs

theorem Ordered.earlier (h : Ordered lo hi xs) (before : a ≤ lo) : Ordered a hi xs := by
  cases xs with
  | nil => exact Nat.le_trans before h
  | cons _ _ => exact ⟨Nat.le_trans before h.1,h.2⟩

theorem Ordered.append (h : Ordered a b xs) (t : Ordered b c ys) : Ordered a c (xs++ys) := by
  induction xs generalizing a with
  | nil => exact t.earlier h
  | cons _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

def Gathered (s : String) (chars : List Char) (pos : Nat) (info result : LineInfo) :=
  ∃ used spans, used <+: chars ∧ result.count = info.count + used.count '\n' ∧
    result.blocks.toList = info.blocks.toList ++ spans ∧ Ordered pos (pos+width used) spans ∧
    ∀ r ∈ spans, Occurs s r

private theorem same : Gathered s chars pos info info := ⟨[],[],List.nil_prefix,rfl,by simp,Nat.le_refl _,by simp⟩

theorem Inspection.gathered (h : Inspection chars pos info data) (src : Suffix s pos chars) (ok : data = some out) :
    Gathered s chars pos info out := by
  induction h with
  | eof | lf => cases ok; exact same
  | fail => cases ok
  | @more c cs piece rest pos init result _ best live tail ih =>
    have image := best.split ▸ src
    obtain ⟨used,rs,⟨rem,cut⟩,count,items,order,occurs⟩ := ih image.advance ok
    have full : piece ++ used <+: c :: cs := ⟨rem,by rw [List.append_assoc,cut,←best.split]⟩
    have lines : out.count = init.count + (piece ++ used).count '\n' := by
      simpa [included,Nat.add_assoc] using count
    by_cases block : select true c cs = .block
    · let span := BlockRange.mk pos (pos+width piece)
      have occurrence : Occurs s span := by
        refine ⟨piece,rest,image,?_,live,rfl⟩
        rw [←best.split]
        simpa [block,Grammar.Lexer.Category.form] using best
      refine ⟨piece++used,span::rs,full,lines,?_,?_,List.forall_mem_cons.mpr ⟨occurrence,occurs⟩⟩
      · simpa [span,included,block] using items
      · simp only [Ordered,span,Text.width_append,←Nat.add_assoc]
        exact ⟨Nat.le_refl _,by omega,order⟩
    · refine ⟨piece++used,rs,full,lines,?_,?_,occurs⟩
      · simpa [included,block] using items
      · rw [Text.width_append,←Nat.add_assoc]
        exact order.earlier (by omega)

theorem Summary.gathered (h : Summary part tail pos table info) (src : Suffix s pos (part ++ tail)) :
    Gathered s (part ++ tail) pos {} info := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,o,scan,rfl⟩
  · exact same
  cases o
  · exact same
  · exact scan.gathered src rfl

theorem Observed.ranges (h : Observed text row table info) :
    ∃ used rest, Suffix text row.slice.startPos.byteIdx (used ++ rest) ∧ info.count = used.count '\n' ∧
      Ordered row.slice.startPos.byteIdx (row.slice.startPos.byteIdx + width used) info.blocks.toList ∧
      ∀ r ∈ info.blocks.toList, Occurs text r := by
  obtain ⟨tail,src,info_⟩ := h
  obtain ⟨used,spans,⟨rest,eq⟩,count,blocks,ordered,occurs⟩ := info_.gathered src
  have same_ : info.blocks.toList = spans := blocks
  rw [same_]
  exact ⟨used,rest,eq.symm ▸ src,by simpa using count,ordered,occurs⟩

end ViveProofs.CoreSyntax.Comments
