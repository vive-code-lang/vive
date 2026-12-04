-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Fields
import ViveProofs.Parser.Family.Fragment.Packing
import ViveProofs.Parser.Family.Lines.Text

/-! Joining preserves the output ordinal, its entire spelling and
    its origin. Physical traversal omits a final empty spelling.
    The row map also distinguishes no output from one empty row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamily DeclarationFamilies)
namespace Lines
open Vive.Source.Rows (all)
open Fragment (joined packed)
open CoreSyntax.File (visitedFields)
open Vive.Surface.Frame renaming Expansion → Image

theorem split (h : OutputRows rows) (nonempty : rows ≠ []) : (joined rows).splitOn "\n" = rows.map ExpandedRow.text :=
  (Text.splitOn_iff _ '\n').mpr (Text.Delimited.separate (by simpa using nonempty) h.written)

def Mapped (e : Image) (i : Nat) (r : ExpandedRow) :=
  (e.source.splitOn "\n")[i]? = some r.text ∧ e.site? (i+1) = some r.origin

theorem mapped_iff {i : Nat} (h : OutputRows rows) : Mapped (packed rows) i r ↔ rows[i]? = some r := by
  by_cases empty : rows = []
  · subst rows; simp [Mapped,Fragment.site_iff]
  unfold Mapped
  rw [show (packed rows).source = joined rows from rfl,split h empty,Fragment.site_iff,List.getElem?_map]
  cases got : rows[i]? with
  | none => simp
  | some x => cases x; cases r; simp

theorem ordered (h : OutputRows rows) :
    (all (joined rows)).toList.map (fun r => r.slice.toString) = visitedFields (rows.map ExpandedRow.text) := by
  rw [CoreSyntax.File.all_fields]
  by_cases empty : rows = []
  · subst rows
    have e : "".splitOn "\n" = [""] := (Text.splitOn_iff _ '\n').mpr (.last (by simp))
    change visitedFields ("".splitOn "\n") = []
    rw [e]; rfl
  rw [split h empty]

def Active (e : Image) (i : Nat) (r : ExpandedRow) := r.text ≠ "" ∨ e.site? (i+2) ≠ none

def Visited (e : Image) (i : Nat) (r : ExpandedRow) :=
  ∃ line, (all e.source)[i]? = some line ∧ line.slice.toString = r.text ∧ e.site? line.number = some r.origin

private theorem physical_field (h : OutputRows rows) :
    (∃ line, (all (joined rows))[i]? = some line ∧ line.slice.toString = text) ↔
      (rows.map ExpandedRow.text)[i]? = some text ∧ (text ≠ "" ∨ (packed rows).site? (i+2) ≠ none) := by
  have hit := congrArg (fun xs : List String => xs[i]?) (ordered h)
  have left := congrArg (fun x => x = some text) hit
  simpa [CoreSyntax.File.visited_fields_iff,packed,Image.site?] using left.to_iff

theorem visited_iff {i : Nat} (h : OutputRows rows) :
    Visited (packed rows) i r ↔ rows[i]? = some r ∧ Active (packed rows) i r := by
  constructor
  · rintro ⟨line,at_,txt,site⟩
    rw [(CoreSyntax.File.lookup at_).1] at site
    have hit := (mapped_iff h).mp ⟨(CoreSyntax.File.field at_).trans (congrArg some txt),site⟩
    exact ⟨hit,((physical_field h).mp ⟨line,at_,txt⟩).2⟩
  · rintro ⟨hit,active⟩
    have text : (rows.map ExpandedRow.text)[i]? = some r.text := by simp [hit]
    obtain ⟨l,read,txt⟩ := (physical_field h).mpr ⟨text,active⟩
    exact ⟨l,read,txt,by rw [(CoreSyntax.File.lookup read).1]; exact ((mapped_iff h).mpr hit).2⟩

theorem actual {i : Nat} (h : OutputRows rows) (hit : (all (joined rows))[i]? = some l) :
    ∃ r, rows[i]? = some r ∧ r.text = l.slice.toString ∧ (packed rows).site? l.number = some r.origin := by
  have field := ((physical_field h).mp ⟨l,hit,rfl⟩).1
  rw [List.getElem?_map] at field
  obtain ⟨r,index,txt⟩ := Option.map_eq_some.mp field
  rw [(CoreSyntax.File.lookup hit).1]
  exact ⟨r,index,txt,((mapped_iff h).mpr index).2⟩

end Lines

end ViveProofs.Parser.Family
