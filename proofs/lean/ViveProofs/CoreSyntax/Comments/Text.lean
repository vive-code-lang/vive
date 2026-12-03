-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Ordering

/-! Render ordered template comments as spaces. Intervening and
    trailing source spans are exact copies of their Unicode scalars,
    and line breaks within each comment remain at their positions. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (Suffix width)
open Grammar.Lexer (Block Longest)
open Vive.Surface.Lexer (BlockRange)
open Vive.Source.Comments (State blank blanks appendSpan)

inductive Render : Nat → List BlockRange → List Char → List Char → Prop
  | tail : Render start [] rest rest
  | mask (from_ : span.first = start + width gap) (stop : span.stop = span.first + width piece)
      (comment : Longest Block (piece++rest) piece rest) (next_ : Render span.stop spans rest after_) :
      Render start (span::spans) (gap ++ (piece ++ rest)) (gap ++ (piece.map blank ++ after_))

theorem valid_render (ok : ValidRanges text start spans) (src : Suffix text start chars) :
    ∃ view, Render start spans chars view := by
  induction spans generalizing start chars with
  | nil => exact ⟨_,.tail⟩
  | cons span ranges ih =>
    obtain ⟨⟨begin,_,tail⟩,all⟩ := ok
    obtain ⟨piece,rest,data,best,_,end_⟩ := all span (.head _)
    obtain ⟨gap,rfl,first⟩ := between src data begin
    have rest_ : Suffix text span.stop rest := by rw [end_]; exact data.advance
    obtain ⟨ys,next_⟩ := ih ⟨tail,(List.forall_mem_cons.mp all).2⟩ rest_
    exact ⟨_,.mask first.symm end_ best next_⟩

private theorem collect_blanks (chars : List Char) (acc : String) :
    chars.foldl (fun s c => s.push (blank c)) acc = acc ++ String.mk (chars.map blank) := by
  induction chars generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih]
    apply congrArg String.mk
    simp

theorem blanks_eq (src : String) : blanks src = String.mk (src.toList.map blank) := by
  rw [blanks,String.foldl,(Suffix.start src).foldl (i:=0),collect_blanks]
  simp

private def finish (s : String) (acc : Nat × String) := acc.2 ++ s.extract ⟨acc.1⟩ s.endPos

private theorem remaining (src : Suffix s start rest) : s.extract ⟨start⟩ s.endPos = String.mk rest := by
  have h : Suffix s start (rest ++ []) := by simpa using src
  change s.extract ⟨start⟩ ⟨s.utf8ByteSize⟩ = _
  rw [src.size,h.extract]

private theorem appendSpan_eq {span : BlockRange} (src : Suffix text start (gap ++ (piece ++ rest)))
    (begin : span.first = start+width gap) (stop : span.stop = span.first+width piece) :
    appendSpan text (start,acc) span = (span.stop,acc ++ String.mk gap ++ String.mk (piece.map blank)) := by
  unfold appendSpan
  dsimp only
  rw [stop,begin,src.extract,src.advance.extract,blanks_eq]
  rfl

private theorem Render.complete (h : Render start ranges chars shown) (src : Suffix text start chars) (acc : String) :
    finish text (ranges.foldl (appendSpan text) (start,acc)) = acc ++ String.mk shown := by
  induction h generalizing acc with
  | tail => simp [Comments.finish,remaining src]
  | @mask start gap piece rest _ _ span begin stop _ tail ih =>
    have after_ : Suffix text span.stop rest := by rw [stop,begin]; exact src.advance.advance
    rw [List.foldl_cons,appendSpan_eq src begin stop,ih after_]
    apply congrArg String.mk
    simp

theorem Render.shown (s : State) (h : Render 0 s.blocks.toList src.toList out) : s.templateText src = String.mk out := by
  unfold State.templateText
  split
  · rename_i empty
    have nil : s.blocks.toList = [] := by simpa using empty
    rw [nil] at h
    cases h
    rfl
  · rw [←Array.foldl_toList]
    have complete := h.complete (Suffix.start src) ""
    simp only [String.empty_append] at complete
    exact complete

theorem templateText_iff : (Vive.Source.Comments.inspect src).templateText src = out ↔
    ∃ ranges, Inventory src ranges ∧ Render 0 ranges src.toList out.toList := by
  let s := Vive.Source.Comments.inspect src
  constructor
  · intro filled
    obtain ⟨view,scan⟩ := valid_render (intervals src) (Suffix.start src)
    have spell := scan.shown s
    rw [filled] at spell
    rw [spell]
    exact ⟨_,inventory_iff.mp rfl,scan⟩
  · rintro ⟨ranges,found,scan⟩
    rw [←inventory_iff.mpr found] at scan
    exact scan.shown s

end ViveProofs.CoreSyntax.Comments
