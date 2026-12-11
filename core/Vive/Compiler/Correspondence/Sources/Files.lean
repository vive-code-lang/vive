-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Check
import Vive.Compiler.Correspondence.Sources.Readers
import Vive.Source.Module.Values
import Vive.Surface.ModuleGraph.Traversal

/-! Restore the captured source closure of a file or provider client. -/
namespace Vive.Compiler.Correspondence
open Core

open Catalog (declaredProvider frameLayouts missing)

private def moduleSources (files : Source.Files) (names : Definitions) (file : String) : Result ValueSources := do
  let some snapshot := files.surfaceCaptures[file]? | missing
  let docs := files.lexicalTexts.insertMany files.texts
  let f ← files.admitValues (← Surface.ModuleGraph.restore snapshot docs)
  let scope := files.names.getD file {}
  let (layouts,_) ← f.physical
  return ValueSources.of f.toPipeline layouts (names.resolve file ∘ scope.symbol)

private def mixedSources (files : Source.Files) (names : Definitions) (file : String) : Result ValueSources := do
  let (_,_,front) ← match files.surfaceCaptures[file]? with
    | some c => files.admitFrame (← Surface.ModuleGraph.restore c (files.lexicalTexts.insertMany files.texts))
    | none =>
      let some text := files.texts.lookup file | missing
      Source.frameWithValues file text (some file)
  let some front := front | missing
  let scope := files.names.getD file {}
  let (_,targets) := Source.valueCalls front.graph
  let (layouts,_) ← front.physical (Source.sharedTargets front targets)
  return ValueSources.of front.toPipeline layouts (names.resolve file ∘ scope.symbol)

/-- Admission and lexical replay read the same original modules. Holding
    the parse with its inputs also prevents an edited file from reusing it. -/
structure FileSource extends Source.Files where
  parsed : Thunk (Result (List Source.Module))
  retained : parsed = Thunk.mk fun _ => toFiles.modules

instance : Coe FileSource Source.Files := ⟨FileSource.toFiles⟩

def FileSource.of (files : Source.Files) : FileSource :=
  ⟨files,deferredIndex fun _ => files.modules,rfl⟩

theorem FileSource.of_files (src : FileSource) : FileSource.of src.toFiles = src := by
  cases src with | mk files modules retained => cases retained; rfl

def FileSource.check (src : FileSource) (configure : Program → Result Program := pure) : Result Checked :=
  src.parsed.get.bind fun modules => Compiler.check modules configure

theorem FileSource.check_eq (src : FileSource) (configure : Program → Result Program) :
    src.check configure = Compiler.fromFiles src.toFiles configure := by
  unfold FileSource.check
  rw [src.retained]
  rfl

def FileSource.tables (src : FileSource) (p : Checked) : Tables.Pool :=
  {names := Definitions.index p,modules := src.parsed}

abbrev fileTables (files : Source.Files) (p : Checked) := (FileSource.of files).tables p

/-- Restore captured lexical source once per queried module. -/
def FileSource.catalog (src : FileSource) (p : Checked) : Catalog :=
  let files := src.toFiles
  let tables := src.tables p
  let names := tables.names
  let modules := tables.modules
  let layouts := Thunk.mk fun _ => modules.get.bind (frameLayouts p tables)
  let children := deferredIndex fun _ => do
    if !p.procs.any (fun q => !q.decl.childWindows.isEmpty) then return {}
    Slices.index (← Frontend.declarations (← modules.get)).program
  let values := files.surfaceModules.map fun file _ => Thunk.mk fun _ => moduleSources files names file
  let pending := indexDocuments files.frames.toList fun file unit =>
    let imports := files.frameImports.getD file {}
    let env := (Source.FrameInterface.ofModule unit.unit).map imports.includeProvider
    let values := Thunk.mk fun _ => mixedSources files names file
    let entries := FrameEntries.of unit
    let scope := files.names.getD file {}
    let readers := env.map fun e =>
      Readers.of (p.procs.filter (·.decl.origin == file)) (·.decl) fun lookup =>
        frameSource layouts e entries file scope.types (lookup.resolve names ∘ scope.symbol)
    (readers,values)
  let docs := indexDocuments files.texts fun file text =>
    let prepared := files.preparedFrames.getD file {}
    if prepared.headers.isEmpty && !Source.hasEmbedded text then none else
      let imports := files.frameImports.getD file {}
      let snapshot := Surface.Package.FramedText.ofFile text prepared (files.names.getD file {}) imports.tables
      some (LogicalSource.prepare layouts (imports.includeProvider prepared.localScope) file snapshot)
  Catalog.ofProgram p (tables := tables) fun proc => do
    if ← declaredProvider layouts names p proc then return none
    if Frame.providerForwarder p proc then return none
    withProjection (← children.get) proc fun target lookup => do
      let origin := lookup.origin
      if let some module := values[origin]? then
        let some c := (← module.get).lookup target.name | missing
        return some (.value c)
      if let some doc := pending[origin]? then
        let (readers,module) := doc.get
        if let some source ← ((← readers).get lookup).read target then return some source
        let some c := (← module.get).lookup target.name | missing
        return some (.value c)
      let some doc := docs[origin]?.bind Thunk.get | return none
      directSource doc target (lookup.resolve names ∘ (files.names.getD origin {}).symbol)

abbrev fileCatalog (files : Source.Files) (p : Checked) := (FileSource.of files).catalog p

/-- Keep the client's admitted lexical types and provider call plans.
    Workers from the library still use their own defining files. -/
def clientCatalog (src : FileSource) (front : Surface.Frontend) (p : Checked) : Result Catalog := do
  let origin := front.graph.modules[0]!.path
  let resolve := (Definitions.index p).resolve origin
  let (layouts,_) ← front.physical
  let values := ValueSources.of front.toPipeline layouts resolve
  let provider := src.catalog p
  return Catalog.ofProgram p (tables := provider.tables) fun q => do
    if q.decl.origin != origin then return ← provider q.decl.name
    if let some units := front.operations then
      let u ← units.member q.decl.sourceName
      let d ← Frame.operation u origin
      return some (.framed {signature := d.procedure.get!.frame,body := {tokens := #[]},
                            declaration := d,operation? := some u,resolve})
    let some c := values.lookup q.decl.name | missing
    return some (.value c)

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

end Vive.Compiler.Correspondence
