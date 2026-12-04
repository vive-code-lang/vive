-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Expansion
import ViveProofs.Parser.Family.Authorship.Column
import ViveProofs.Parser.Family.Lines.Source

/-! The family loader supplies authored files and column origins.
    Physical line numbers also require single-line code members. The location returned
    by the compiler for a generated line names an original field
    of the input package. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open Vive.Source (Line)
open Vive.Source.Rows (all)
open Loader (Stored SourceRow)

theorem origin (h : SourceRow files path p i r) :
    ∃ table src ty addr, Stored files table path src ty p ∧ Loader.From files table path src i addr r ∧
      Trail files.texts path addr r := by
  obtain ⟨table,src,ty,a,stored,proof⟩ := h
  exact ⟨table,src,ty,a,stored,proof,reached proof.1 stored.present (imported stored.inventory path)⟩

theorem original (h : SourceRow files path p i r) : Original files.texts path r := by
  obtain ⟨_,_,_,_,_,_,trail⟩ := origin h
  exact trail.final

theorem stored {i : Nat} (h : Stored files table path src ty p) (chosen : p.expansion = some e)
    (hit : (all e.source)[i]? = some l) (books : Lines.Projection.Books (Loader.fileCodes files path)) :
    ∃ r, SourceRow files path p i r ∧ r.text = l.slice.toString ∧ e.site? l.number = some r.origin ∧
      Original files.texts path r := by
  obtain ⟨addr,r,proof,txt,site⟩ := h.visits chosen hit books
  have row : SourceRow files path p i r := ⟨_,_,_,addr,h,proof⟩
  exact ⟨r,row,txt,site,original row⟩

theorem loaded {files : Files} {path : String} {i : Nat} (run : files.bindFrameImports focus seed symbol types = .ok result)
    (new : files.preparedFrames[path]? = none) (found : result.preparedFrames[path]? = some p) (chosen : p.expansion = some e)
    (hit : (all e.source)[i]? = some l) (books : Lines.Projection.Books (Loader.fileCodes files path)) :
    ∃ r, SourceRow files path p i r ∧ r.text = l.slice.toString ∧ e.site? l.number = some r.origin ∧
      Original files.texts path r := by
  obtain ⟨_,_,_,pick⟩ := Loader.fresh run new found
  exact stored pick chosen hit books

theorem transferred {line : Line} (h : Stored files table path src ty p) (chosen : p.expansion = some e)
    (name : line.file = some path) (site : e.site? line.number = some o) :
    ∃ r, SourceRow files path p (line.number-1) r ∧ r.origin = o ∧ Relocated files.texts r line (e.locate line) := by
  cases num : line.number with
  | zero => rw [num] at site; cases site
  | succ i =>
    rw [num] at site
    obtain ⟨a,r,proof,rfl,hops⟩ := (h.addresses_iff chosen).mp site
    have source : SourceRow files path p i r := ⟨_,_,_,a,h,proof,hops⟩
    exact ⟨r,source,rfl,locate (by simpa [name] using original source) (by rwa [num])⟩

end Authorship

end ViveProofs.Parser.Family
