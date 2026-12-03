-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Site

/-! Every retained procedure row identifies its exact original line
    in the source file. The header and all body instructions have
    source byte intervals and one-based physical line numbers. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

theorem Authored.written (a : Authored text r) : lineTokens r.slice = File.written r :=
  (a.words _).mpr ((Unicode.tokens_iff _).mp rfl)

theorem Document.position (doc : Document text rows last) (split : rows = pre ++ r :: post) :
    r.number = pre.length+1 ∧ Authored text r := by
  apply doc.index
  rw [split]
  simp

theorem Interval.source_header (i : Interval file r body d) (pos : Authored text r) :
    ∃ src p, Text.Suffix text r.slice.startPos.byteIdx src ∧ d.procedure = some p ∧ Header.SourceHeader src p d.isPrivate := by
  obtain ⟨p,found,sig⟩ := i.declared
  obtain ⟨tail,at_⟩ := pos.spelling
  have span := pos.boundary
  have last := (lineEnd_iff (Nat.le_trans span.ordered span.valid)).mpr span
  have read : lineTokens ⟨text,r.slice.startPos,⟨lineEnd text r.slice.startPos.byteIdx⟩⟩ = written r := by
    rw [last,←pos.source]
    exact pos.written
  obtain ⟨_,_,first,lex⟩ := (Unicode.lineWords_iff at_).mp read
  refine ⟨_,p,at_,found,_,_,_,first,lex,sig,?_⟩
  rw [Declaration.isPrivate,i.opening]; rfl

theorem Interval.line_iff (i : Interval file r body d) :
    ln ∈ d.body.toList ↔ ∃ x ∈ body, written x ≠ [] ∧ ln = lineAt file x := by
  rw [i.instructions,retained,List.mem_filterMap]
  constructor
  · rintro ⟨x,mem,ok⟩
    split at ok
    · contradiction
    · exact ⟨x,mem,by assumption,(Option.some.inj ok).symm⟩
  · rintro ⟨x,mem,full,rfl⟩
    exact ⟨x,mem,if_neg full⟩

/-- The physical ordinal is an index into this document's row stream.
    It locates the exact tokens and source interval. -/
def At (text : String) (file : Option String) (rows : List Row) (line : Line) :=
  ∃ r, rows[line.number - 1]? = some r ∧ Authored text r ∧ line = lineAt file r

private theorem at_loc (doc : Document text rows stop) (split : rows = pre ++ r :: post) :
    At text file rows (lineAt file r) := by
  obtain ⟨n,a⟩ := doc.position split
  refine ⟨r,?_,a,rfl⟩
  change rows[r.number-1]? = some r
  rw [n,split]; simp

theorem Site.positions (d_ : Site file rows d) (doc : Document text rows stop) :
    At text file rows d.header ∧
      ∃ end_ : Row, rows[end_.number - 1]? = some end_ ∧ written end_ = ["end"] ∧
        ∀ ln ∈ d.body.toList, At text file rows ln ∧ d.header.number < ln.number ∧ ln.number < end_.number := by
  obtain ⟨pre,head,body,last,more,split,i,close⟩ := d_
  have headerPos : rows = pre ++ head :: (body ++ last :: more) := split
  have markerPos : rows = (pre ++ head :: body) ++ last :: more := by simp [split]
  have start := (doc.position headerPos).1
  have finish := (doc.position markerPos).1
  have closing : rows[last.number - 1]? = some last := by
    rw [finish,Nat.add_sub_cancel,markerPos]
    rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  refine ⟨by rw [i.opening]; exact at_loc doc headerPos, last,closing,close,?_⟩
  intro ln mem
  obtain ⟨x,m,_,rfl⟩ := i.line_iff.mp mem
  obtain ⟨before,after,eq⟩ := List.append_of_mem m
  have sight : rows = (pre ++ head :: before) ++ x :: (after ++ last :: more) := by simp [split,eq]
  have rowAt := (doc.position sight).1
  refine ⟨at_loc doc sight,?_⟩
  rw [i.opening]
  change head.number < x.number ∧ x.number < last.number
  rw [start,rowAt,finish,eq]
  simp only [List.length_append,List.length_cons]
  omega

end ViveProofs.CoreSyntax.File
