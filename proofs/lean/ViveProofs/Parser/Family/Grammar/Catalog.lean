-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Item

/-! Every row in a named source is also a valid fixed-width literal
    row, with the same ordered cells and the same next token. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

namespace Catalog

private def more (tuple : Bool) := if tuple then accept "," else Frame.Family.moreTableCells

private theorem mark (h : Reads (more tuple) s b t) : Required (tuple && b) "," s t := by
  cases tuple
  · simp [more,Frame.Family.moreTableCells] at h
    obtain ⟨_,⟨_,eq⟩,_⟩ := h
    exact eq
  · cases b
    · exact (reads_accept_no.mp h).2
    · exact reads_accept_yes.mp h

private theorem cells (h : Series (Reads Frame.Family.rowValue) (Reads (more tuple)) s vs t)
    (start : Required flag "," before s) : RowCells RowValue tuple flag before vs t := by
  induction h generalizing flag before with
  | last one done =>
    have end_ := mark done
    simp [Required] at end_
    cases end_
    exact .cons start (rowValue_iff.mp one) .nil
  | next one sep rest ih =>
    have next_ := mark sep
    simp only [Bool.and_true] at next_
    exact .cons start (rowValue_iff.mp one) (ih next_)

theorem row (read : Reads Frame.Family.tableRow s vs t) :
    0 < vs.size ∧ ∃ tuple, Row tuple vs.size s vs t := by
  unfold Frame.Family.tableRow at read
  simp only [reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left'] at read
  by_cases tuple : Frame.Family.tupleRow s
  case neg =>
    simp only [tuple,Bool.false_eq_true,↓reduceIte] at read
    have tail := read
    change Reads (Frame.Family.series Frame.Family.rowValue (more false)) s vs t at tail
    have seq := series_iff.mp tail
    exact ⟨by simpa using List.length_pos_iff.mpr seq.nonempty,
      false,rfl,_,_,rfl,cells seq rfl,rfl⟩
  · simp only [tuple,↓reduceIte] at read
    obtain ⟨_,u,left,tail⟩ := (reads_bind ..).mp read
    obtain ⟨values,v,body,end_⟩ := (reads_bind ..).mp tail
    obtain ⟨_,w,right,done⟩ := (reads_bind ..).mp end_
    obtain ⟨rfl,rfl⟩ := (reads_pure _).mp done
    change Reads (Frame.Family.series Frame.Family.rowValue (more true)) _ _ _ at body
    have seq := series_iff.mp body
    exact ⟨by simpa using List.length_pos_iff.mpr seq.nonempty,
      true,rfl,_,_,reads_expect.mp left,cells seq rfl,reads_expect.mp right⟩

theorem entry (read : Reads Frame.Family.tableLine s line t) (found : (site_,vs) ∈ line.toList) :
    ∃ start stop tuple, site_ = (token start).toSite ∧ 0 < vs.size ∧
      Reads (Frame.Family.row tuple vs.size) start vs stop := by
  obtain ⟨start,stop,h⟩ := (series_iff.mp read).every found
  simp [Frame.Family.locatedRow,eq_comm] at h
  obtain ⟨_,_,⟨eq,rfl⟩,read,site⟩ := h
  obtain ⟨positive,tuple,same⟩ := row read
  exact ⟨start,stop,tuple,eq ▸ site,positive,row_iff.mpr same⟩

end Catalog

namespace Form

theorem catalogRow (valid : StaticSchema g) (raw : Input s) (read : Reads Frame.Family.tableRow s vs t) :
    Syntax g staticItem s t := by
  obtain ⟨positive,_,same⟩ := Catalog.row read
  exact tableRow valid raw same positive

end Form
end ViveProofs.Parser.Family
