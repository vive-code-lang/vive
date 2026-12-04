-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Authorship.Source
import ViveProofs.CoreSyntax.Headers.Location

/-! Look up a logical header by the key selected by the actual
    package loader. Its generated keyword, final expansion address,
    and relocated input coordinates belong to the same declaration. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts)
open Vive.Surface.Frame (RowOrigin ExpandedRow DeclarationFamily DeclarationFamilies FamilyBody)
namespace Authorship
open Vive.Source (Line FrameSource)
open Vive.Surface.Frame renaming Expansion → Image
open CoreSyntax.Headers (SourcePoint LogicalHeader)
open Parser.Headers (Point)
open Loader (SourceRow Selected Stored)

structure HeaderSite (texts : Texts) (file : Option String) (e : Image) (n : Nat) (row : ExpandedRow)
    (line : Line) : Prop where
  input : Point (file.getD "<source>") file n row.text line
  indexed : e.site? n = some row.origin
  original : Original texts (file.getD "<source>") row
  location : Relocated texts row line (e.locate line)

private theorem make (p : Point (file.getD "<source>") file n row.text line) (hit : e.site? n = some row.origin)
    (r : Original texts (file.getD "<source>") row) : HeaderSite texts file e n row line :=
  ⟨p,hit,r,locate (by rwa [p.file]) (by rwa [p.number])⟩

theorem prepared_header (exp : Vive.Source.prepareFrame text file deps exports types codes = .ok p)
    (mapped : p.expansion = some e) (hit : p.headers[n]? = some h)
    (included : (file.getD "<source>",text) ∈ files) (defs : Scope files deps)
    (books : Lines.Projection.Books codes := by exact Lines.Projection.init) :
    ∃ addr row, Expansion.Reached file text deps (n-1) addr row codes ∧ Trail files (file.getD "<source>") addr row ∧
      HeaderSite files file e n row h.declaration.header := by
  have src := (Loader.prepare_iff.mp exp).expand.trans (congrArg Except.ok mapped)
  have head := CoreSyntax.Headers.header_site exp hit
  simp only [CoreSyntax.Headers.input,mapped,Option.map_some,Option.getD_some] at head
  obtain ⟨_,index,num,point⟩ := head
  obtain ⟨addr,r,read,eq,site,trail⟩ := address src included defs index books
  rw [←eq] at point
  rw [num] at site
  exact ⟨addr,r,read,trail,make point site trail.final⟩

theorem standalone_header (exp : Vive.Source.prepareFrame text file {} exports types = .ok p)
    (mapped : p.expansion = some e) (hit : p.headers[n]? = some h) :
    ∃ addr row, Expansion.Reached file text {} (n-1) addr row ∧
      HeaderSite [(file.getD "<source>",text)] file e n row h.declaration.header := by
  obtain ⟨addr,r,read,_,site⟩ := prepared_header exp mapped hit (List.mem_singleton.mpr rfl) empty
  exact ⟨addr,r,read,site⟩

def Published (files : Files) (path : String) (p : FrameSource) (n : Nat) (h : LogicalHeader) : Prop :=
  match p.expansion with
  | none => ∃ src, (path,src) ∈ files.texts ∧ SourcePoint src (some path) n h.declaration.header
  | some e => ∃ r, SourceRow files path p (n-1) r ∧ HeaderSite files.texts (some path) e n r h.declaration.header

theorem selected_header (frame : Loader.Selected files path p) (hit : p.headers[n]? = some h)
    (books : Lines.Projection.Books (Loader.fileCodes files path)) : Published files path p n h := by
  obtain ⟨table,src,ty,chosen⟩ := frame
  have exp := Loader.prepare_iff.mpr chosen.ready
  unfold Published
  cases which : p.expansion with
  | none =>
    refine ⟨src,chosen.present,?_⟩
    simpa [CoreSyntax.Headers.input,which] using CoreSyntax.Headers.header_site exp hit
  | some e =>
    obtain ⟨a,r,read,_,site⟩ := prepared_header exp which hit chosen.present (imported chosen.inventory path) books
    exact ⟨r,⟨table,src,ty,a,chosen,read,fun _ m => read.authored chosen.inventory chosen.present m⟩,site⟩

theorem loaded_header {files : Files} {path : String}
    (run : files.bindFrameImports focus seed symbol types = .ok result)
    (new : files.preparedFrames[path]? = none) (found : result.preparedFrames[path]? = some p) (hit : p.headers[n]? = some h)
    (books : Lines.Projection.Books (Loader.fileCodes files path)) : Published files path p n h :=
  selected_header (Loader.fresh run new found) hit books

theorem requested_header {files : Files} {path : String} (run : files.bindFrameImports focus seed symbol types = .ok result)
    (file_ : (name,src) ∈ files.texts) (active : Directive.Requested src)
    (found : result.preparedFrames[path]? = some p) (hit : p.headers[n]? = some h)
    (books : Lines.Projection.Books (Loader.fileCodes files path)) : Published files path p n h :=
  selected_header (Loader.requested run file_ active found) hit books

end Authorship

end ViveProofs.Parser.Family
