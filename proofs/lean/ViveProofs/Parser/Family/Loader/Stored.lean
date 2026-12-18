-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Loader.Header
import ViveProofs.Parser.Family.Loader.Cache
import ViveProofs.Parser.Family.Loader.Interface

/-! A fresh frame records the text, bindings and expansion catalog
    observed by the provider pass. Later names do not rebind a template. -/
namespace ViveProofs.Parser.Family.Loader
open Vive.Source (Files FrameSource ExpandedSource prepareFrame)
open Lines.Projection (Books)
open Diagnostics.Captured (installed)

structure Stored (files : Files) (table : Snapshot) (path src : String) (ty : Vive.Source.HeaderBindings) (p : FrameSource) : Prop where
  inventory : (table.lexical files).availableFamilies = .ok table.families
  present : (path,src) ∈ files.texts
  ready : ∃ raw, Ready src (some path) (table.imports files path) false ty raw table.codes ∧ Updated raw p
  books : Books table.codes

theorem Stored.imports (s : Stored files table path src ty p) :
    Scope.Imports (table.lexical files) path (table.imports files path) := Scope.imports s.inventory

theorem Stored.expand (s : Stored files table path src ty p) :
    Vive.Source.expandFrame (some path) src (table.imports files path) table.codes = .ok p.expansion := by
  obtain ⟨_,read,edit⟩ := s.ready
  rw [edit.expansion]
  exact read.expand

def Selected (files : Files) (path : String) (p : FrameSource) := ∃ env src types, Stored files env path src types p

private theorem selected (backed : SourceBacked files)
    (names : files.bindFileNames symbol = .ok linked)
    (built : linked.planHeaders keys {} {} types symbol = .ok plan)
    (hit : ∃ i ∈ plan.sources, ∃ raw, Candidate plan key i raw ∧ Updated raw p) :
    Selected files key p := by
  obtain ⟨i,member,raw,⟨rfl,parsed⟩,edit⟩ := hit
  obtain ⟨known,text,defs⟩ := inventory names backed
  have source_ := planned built Lines.Projection.init i member
  let table : Snapshot := ⟨linked.names,linked.families,i.codes⟩
  refine ⟨table,i.source,plan.bindings i.file,?_,text ▸ source_.present,?_,source_.books⟩
  · unfold Files.availableFamilies Files.discoverFamilies at known ⊢
    rw [text] at known
    exact known
  have env : plan.templates i.file = table.imports files i.file := by
    rw [(scopes built).2]
    have origins : linked.definitionScope? = (table.lexical files).definitionScope? := by
      funext owner
      simp only [Files.definitionScope?,Snapshot.lexical,table,defs]
    simp only [Snapshot.imports,Files.templateScopes,origins,Snapshot.lexical,table]
  rw [headers_eq source_,env] at parsed
  exact ⟨raw,prepare_iff.mp parsed,edit⟩

theorem cached {files : Files} {key : String} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (hit : result.preparedFrames[key]? = some p) (backed : SourceBacked files) :
    files.preparedFrames[key]? = some p ∨ Selected files key p := by
  obtain ⟨_,linked,keep|fresh⟩ := bound binding
  · rw [keep.2,(installed linked).1.2.1] at hit
    exact .inl hit
  · obtain ⟨_,_,plan,table,_⟩ := fresh
    exact .inr (selected backed linked plan (table key p hit))

theorem fresh {files : Files} {key : String} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (empty : files.preparedFrames[key]? = none) (hit : result.preparedFrames[key]? = some p)
    (backed : SourceBacked files) : Selected files key p :=
  (cached binding hit backed).resolve_left (by simp [empty])

private theorem needs (req : Directive.Requested src) : Vive.Source.needsFrameImports src := by
  obtain ⟨rs,pos,doc⟩ := CoreSyntax.File.Document.exists src
  unfold Vive.Source.needsFrameImports
  obtain ⟨r,mem,hit⟩ := doc.any_iff.mp (Directive.requested_iff.mpr req)
  exact doc.any_iff.mpr ⟨r,mem,by simp [hit]⟩

theorem invoked {files : Files} (member : (name,src) ∈ files.texts) (req : Directive.Requested src) :
    name ∈ callers files focus seed := by
  apply List.mem_filterMap.mpr
  exact ⟨(name,src),member,by simp [needs req]⟩

theorem populated {files : Files} (member : (name,src) ∈ files.texts) (req : Directive.Requested src) :
    callers files focus seed ≠ [] := by
  have present : name ∈ callers files focus seed := invoked member req
  intro empty
  rw [empty] at present
  contradiction

theorem requested {files : Files} {key : String} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (member : (name,src) ∈ files.texts) (req : Directive.Requested src) (hit : result.preparedFrames[key]? = some p)
    (backed : SourceBacked files) : Selected files key p := by
  obtain ⟨_,linked,keep|fresh⟩ := bound binding
  · rw [←(installed linked).1.1] at member
    exact (populated member req keep.1).elim
  · obtain ⟨_,_,plan,table,_⟩ := fresh
    exact selected backed linked plan (table key p hit)

theorem imported_iff {files : Files} (binding : files.bindFrameImports focus seed symbol types = .ok result)
    (member : (file,src) ∈ files.texts) (req : Directive.Requested src)
    (names : files.bindFileNames (files.symbolsFor symbol) = .ok linked) (backed : SourceBacked files) :
    (result.frameImports.getD file {}).templates.lookup? name = some d ↔ Scope.Visible linked file name d := by
  obtain ⟨_,set,choice⟩ := bound binding
  cases Except.ok.inj (names.symm.trans set)
  obtain ⟨read,same,_⟩ := inventory names backed
  rw [←same] at member
  have called : file ∈ callers linked focus seed := invoked member req
  rcases choice with ⟨none_,_⟩ | ⟨_,plan,built,_,p,base,calls,views⟩
  · rw [none_] at called; contradiction
  have issued := published p base plan seed (files.symbolsFor symbol) file
  obtain ⟨keys,env⟩ := scopes built
  rw [←lexical _ calls file,←views,keys,if_pos called,env] at issued
  obtain ⟨scope,found,eq⟩ := Option.map_eq_some.mp issued
  rw [Std.HashMap.getD_eq_getD_getElem?,found,Option.getD_some,eq]
  exact Scope.imported_iff read

end ViveProofs.Parser.Family.Loader
