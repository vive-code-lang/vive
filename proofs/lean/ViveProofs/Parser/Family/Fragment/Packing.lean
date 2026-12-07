-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment

/-! Joining the leaves of a source expansion appends their text
    with line feeds and retains one origin for every emitted row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment


namespace Fragment
open Vive.Surface.Frame (Expansion)

def joined (rows : List ExpandedRow) : String := String.intercalate "\n" (rows.map ExpandedRow.text)

def packed (rows : List ExpandedRow) : Expansion := ⟨joined rows,(rows.map ExpandedRow.origin).toArray,none⟩

theorem pack_eq (rows : Array ExpandedRow) : Expansion.pack rows = packed rows.toList := by
  unfold Expansion.pack packed joined
  simp only [←Array.toList_map,Array.toArray_toList]

theorem site_iff {rows : List ExpandedRow} : (packed rows).site? (k+1) = some origin ↔ ∃ r, rows[k]? = some r ∧ r.origin = origin := by
  simp [packed,Expansion.site?]

end Fragment

end ViveProofs.Parser.Family
