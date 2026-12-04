-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Projects.Globals.Catalog
import ViveProofs.Diagnostics.Editor.Projects.Globals.Client
import ViveProofs.Inference.Origins.Package.Read

/-! The private destination in a client response comes from the loaded grammar declaration or a registered header of a checked package worker. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

open Vive.Compiler.Package (Member)
open Vive.Surface (ParsedModule Decl)
open Vive.Surface.Package (InputFile SourceIndex)
open Lean.Lsp (Location)
open Inference.Origins.Package (Element element)

theorem Owner.captured {f : OpenFile} (o : Owner p f) (loaded : o.source.sources.index? = some idx)
    (mem : unit ∈ idx.units) (selected : unit.parsed = some parsed) :
    ∃ path, Effects.Package.Manifest.Parsed unit.disk path unit.contents unit.parsed unit.framed := by
  obtain ⟨input⟩ := Packages.Loader.loaded o.build.product loaded
  obtain ⟨_,_,units,_⟩ := input.retained
  obtain ⟨_,path,_,_,source⟩ := input.source_file (units ▸ mem) selected
  exact ⟨path,source⟩

theorem Owner.read {f : OpenFile} (o : Owner p f) (loaded : o.source.sources.index? = some idx)
    (mem : unit ∈ idx.units) (selected : unit.parsed = some parsed) :
    ∃ path, Effects.Package.Manifest.Read true unit.disk path unit.contents parsed := by
  obtain ⟨path,source⟩ := o.captured loaded mem selected
  exact ⟨path,source.read selected⟩

structure Original {p : Project} {f : OpenFile} (o : Owner p f) (k : String) (d : Decl) where
  info : SourceIndex
  unit : InputFile
  parsed : ParsedModule
  source : o.source.sources.index? = some info
  member : unit ∈ info.units
  syntax_ : unit.parsed = some parsed
  disk : Project.documentAt o.spec.request o.image f.index.doc.path unit.disk
  text : unit.contents = f.index.doc.map.source
  authored_ : d ∈ parsed.declarations
  lexical : mine (o.source.sources.privateNames.getD unit.disk {}) k d
  grammar : Element unit.disk f.index.doc.map.source d

theorem Owner.preferred {p : Project} {f : OpenFile} (o : Owner p f)
    (choice : preferred f.index.doc o.spec o.image o.source k = some d) : Nonempty (Original o k d) := by
  obtain ⟨info,loaded,more⟩ := Option.bind_eq_some.mp choice
  obtain ⟨unit,src,more⟩ := Option.bind_eq_some.mp more
  obtain ⟨parsed,read,hit⟩ := Option.bind_eq_some.mp more
  have mem := Array.mem_of_find?_eq_some src
  have path := Array.find?_some src
  simp only [Bool.and_eq_true,beq_iff_eq] at path
  have decl := Array.mem_toList.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hit))
  obtain ⟨_,valid⟩ := o.read loaded mem read
  rw [path.2] at valid
  exact ⟨⟨_,_,_,loaded,mem,read,path.1.2,path.2,decl,List.find?_some hit,element valid decl⟩⟩

inductive Target {p : Project} {f : OpenFile} (o : Owner p f) (k : String) : Location → Prop
  | source_ (decl : Original o k d) : Target o k (address f.index.doc d)
  | worker (mem : m ∈ o.image.unit.members) (local_ : Own f.index.doc o.image m.signature k s)
      (from_ : Registration (request o.publisher o.build.deps) o.source o.image.docs m.signature.name s)
      (site : s.location = some loc) : Target o k loc

/-- A supplied private target is an original grammar declaration in
    the live document or a checked private member whose exact linker
    key has a source declaration in the producer's catalog. -/
theorem Owner.origin {f : OpenFile} (o : Owner p f) (found : o.target k = some loc) : Target o k loc := by
  unfold Owner.target destination at found
  cases read : Globals.preferred f.index.doc o.spec o.image o.source k with
  | some d =>
    obtain ⟨src⟩ := o.preferred read
    rw [read] at found
    cases Option.some.inj found
    exact .source_ src
  | none =>
    rw [read] at found
    obtain ⟨s,private_,loc_⟩ := Option.bind_eq_some.mp (show physical f.index.doc o.image k = some loc from found)
    obtain ⟨m,mem,own_⟩ := supplied private_
    apply Target.worker mem own_ _ loc_
    exact catalog _ _ _ _ _ (o.build.catalog ▸ own_.catalog)

end Projects.Globals

end ViveProofs.Diagnostics.Editor
