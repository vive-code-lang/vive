-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.FileSource
import Vive.Compiler.Correspondence.Sources.Readers

/-! Restore the captured source closure of a file. -/
namespace Vive.Compiler.Correspondence
open Core

open Catalog (declaredProvider frameLayouts)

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
  let docs := indexDocuments files.texts fun file text =>
    let prepared := files.preparedFrames.getD file {}
    if prepared.headers.isEmpty then none else
      let imports := files.frameImports.getD file {}
      let snapshot := Surface.Package.FramedText.ofFile text prepared (files.names.getD file {}) imports.tables
      some (LogicalSource.prepare layouts (imports.includeProvider prepared.localScope) file snapshot)
  Catalog.ofProgram p (tables := tables) fun proc => do
    if ← declaredProvider layouts names p proc then return none
    if Frame.providerForwarder p proc then return none
    withProjection (← children.get) proc fun target lookup => do
      let origin := lookup.origin
      let some doc := docs[origin]?.bind Thunk.get | return none
      LogicalSource.find doc target (lookup.resolve names ∘ doc.snapshot.names.symbol)

abbrev fileCatalog (files : Source.Files) (p : Checked) := (FileSource.of files).catalog p

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

end Vive.Compiler.Correspondence
