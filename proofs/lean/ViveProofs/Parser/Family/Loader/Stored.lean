-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Loader.Cache
import ViveProofs.Parser.Family.Lines.Projection.Imports
import ViveProofs.Diagnostics.Captured.Binding

/-! A newly installed frame comes from a retained input file
    and its template scope. Binding nominal identities preserves
    the text inventory, direct imports and public routes. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files Texts FrameSource FrameInterface FamilyMap prepareFrame)
open Vive.Surface.Frame (TypeNames Callables DeclarationFamilies)
open Vive.Core.Result (bind_ok)
namespace Loader
open Diagnostics.Captured (Installed installed)

private theorem available (h : Installed before after_) : after_.availableFamilies = before.availableFamilies := by
  unfold Files.availableFamilies
  rw [h.1.1]

private theorem imports (h : Installed before after_) :
    after_.importedFamilies table path = before.importedFamilies table path := by
  simp only [Files.importedFamilies,Files.templateProviders,Files.directFamilies,h.2.1,h.publicImports]

def fileCodes (files : Files) (path : String) :=
  (files.bindFileNames.toOption.getD files).declarationCodes {} path

/-- A textual source inventory needs no additional premise on imported rows. -/
theorem text_books {f : Files} (frames : f.frames.isEmpty) (modules : f.surfaceModules.isEmpty)
    (path : String) : Lines.Projection.Books (fileCodes f path) := by
  have bind_ : f.bindFileNames = .ok f := by simp [Files.bindFileNames,frames,modules,pure,Except.pure]
  unfold fileCodes
  rw [bind_]
  change Lines.Projection.Books (f.declarationCodes {} path)
  apply Lines.Projection.declarationCodes _ Lines.Projection.init
  intro file m h
  simp [Files.declaredModule?,Std.HashMap.getElem?_of_isEmpty frames,
    Std.HashMap.getElem?_of_isEmpty modules] at h

structure Stored (files : Files) (table : FamilyMap) (path src : String) (ty : Selection) (p : FrameSource) : Prop where
  inventory : files.availableFamilies = .ok table
  present : (path,src) ∈ files.texts
  ready : Ready src (some path) (ty.templates (files.importedFamilies table path)) false ty.names p (fileCodes files path)

theorem Stored.imports (s : Stored files table path src ty p) :
    Scope.Imports files path (ty.templates (files.importedFamilies table path)) :=
  fun _ _ => Scope.imported_iff s.inventory

def Selected (files : Files) (path : String) (p : FrameSource) := ∃ env src types, Stored files env path src types p

private theorem selected (bound_ : start.bindFileNames = .ok linked) (loaded : linked.availableFamilies = .ok env)
    (chosen : Prepared linked env ty key p) : Selected start key p := by
  obtain ⟨⟨file,src⟩,mem,eq,_,ready⟩ := Scope.Last.hit chosen
  cases eq
  have names := installed bound_
  rw [available names] at loaded
  rw [names.1.1] at mem
  rw [imports names] at ready
  refine ⟨env,src,ty file src,loaded,mem,?_⟩
  unfold fileCodes
  rw [bound_]
  exact ready

theorem cached {files : Files} {key : String} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (hit : result.preparedFrames[key]? = some p) :
    files.preparedFrames[key]? = some p ∨ Selected files key p := by
  obtain ⟨_,linked,keep|fresh⟩ := bound binding
  · rw [keep.2,(installed linked).1.2.1] at hit
    exact .inl hit
  · obtain ⟨_,_,env,table,_⟩ := fresh
    exact .inr (selected linked env ((table key p).mp hit))

theorem fresh {files : Files} {key : String} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (empty : files.preparedFrames[key]? = none) (hit : result.preparedFrames[key]? = some p) : Selected files key p := by
  rcases cached binding hit with kept|taken
  · rw [empty] at kept; cases kept
  · exact taken

private theorem needs (req : Directive.Wanted src deps) : Vive.Source.needsFrameImports src flag := by
  obtain ⟨rs,pos,doc⟩ := CoreSyntax.File.Document.exists src
  unfold Vive.Source.needsFrameImports
  rcases req with family|named
  · obtain ⟨r,mem,hit⟩ := doc.any_iff.mp (Directive.requested_iff.mpr family)
    exact doc.any_iff.mpr ⟨r,mem,by simp [hit]⟩
  · have logical := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp named).1).2
    obtain ⟨r,mem,hit⟩ := doc.any_iff.mp logical
    exact doc.any_iff.mpr ⟨r,mem,by simp [hit]⟩

theorem invoked {files : Files} (member : (name,src) ∈ files.texts) (req : Directive.Wanted src deps) :
    name ∈ callers files focus seed := by
  apply List.mem_filterMap.mpr
  exact ⟨(name,src),member,by simp [needs req]⟩

theorem populated {files : Files} (member : (name,src) ∈ files.texts) (req : Directive.Wanted src deps) :
    callers files focus seed ≠ [] := by
  have present : name ∈ callers files focus seed := invoked member req
  intro empty
  rw [empty] at present
  contradiction

theorem requested {files : Files} {key : String} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (member : (name,src) ∈ files.texts) (req : Directive.Wanted src deps) (hit : result.preparedFrames[key]? = some p) :
    Selected files key p := by
  obtain ⟨_,linked,keep|fresh⟩ := bound binding
  · have text := (installed linked).1.1
    rw [←text] at member
    exact (populated member req keep.1).elim
  · obtain ⟨_,_,env,table,_⟩ := fresh
    exact selected linked env ((table key p).mp hit)

theorem imported_iff {files : Files} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (member : (file,src) ∈ files.texts) (req : Directive.Wanted src deps) :
    (result.frameImports.getD file {}).templates.lookup? name = some d ↔ Scope.Visible files file name d := by
  obtain ⟨linked,installed_,choice⟩ := bound binding
  have names := installed installed_
  rw [←names.1.1] at member
  have called : file ∈ callers linked focus seed := invoked member req
  rcases choice with ⟨none_,_⟩ | ⟨_,env,loaded,_,shared⟩
  · rw [none_] at called; contradiction
  · have initial := (available names).symm.trans loaded
    rw [shared.lookup_iff,←Scope.imported_iff loaded,imports names,Scope.imported_iff initial]
    simp only [called,true_and]

end Loader

end ViveProofs.Parser.Family
