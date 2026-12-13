-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Region

/-! A physical frame declaration is exactly its authored header
    and clause rows. Imported nominal types preserve the entire
    declaration, including its source file and row coordinates. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

def FrameSite (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body last rest, rows = pre ++ head :: (body ++ last :: rest) ∧
    Unfinished body ∧ written last = ["end"] ∧ d = addRows (header (headerAt file head)) file body

theorem Region.frame (region : Region types file rows d) (kind : FrameBlock d) : FrameSite file rows d := by
  obtain ⟨pre,head,body,last,rest,first,span,start,inside,marker,rfl⟩ := region
  have frame : FrameBlock first := by
    unfold FrameBlock Declaration.words at kind
    rw [Names.header] at kind
    exact kind
  rw [start.layout frame]
  exact ⟨pre,head,body,last,rest,span,inside,marker,Names.without_procedure _ rfl⟩

theorem frame_site (physical : direct text) (cache : Original prepared?)
    (read : Vive.Source.parseCore text file imports prepared? = .ok m)
    (member : d ∈ m.declarations.toList) (kind : FrameBlock d) :
    ∃ rows stop, Document text rows stop ∧ FrameSite file rows d := by
  obtain ⟨rows,stop,doc,site⟩ := named_region physical cache read member (.inr kind)
  exact ⟨rows,stop,doc,site.frame kind⟩

end ViveProofs.CoreSyntax.File

