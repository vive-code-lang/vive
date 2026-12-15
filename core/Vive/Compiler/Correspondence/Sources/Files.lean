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

/-- File admission adds a method's progress promise to each bound
    implementation. Recover the same paths from pre-admission declarations. -/
private def inherited (names : Definitions) (program : Program) : Result (Std.HashSet String) := do
  if program.bindings.isEmpty then return {}
  let roots := program.procs.filterMap fun d =>
    if d.deadlockFree then names.locals[(d.origin,d.name)]? else none
  if roots.isEmpty then return {}
  let mut links : Std.HashMap String (List String) := {}
  for b in program.bindings do
    let some method := names.binding? b.origin b.method b.methodIssuer? | continue
    let some worker := names.binding? b.origin b.target b.targetIssuer? | continue
    links := links.insert method (worker :: links.getD method [])
  let targets := (links.getD · [])
  Analysis.Reachable.extendFromRoots (roots.flatMap targets) (pure ∘ targets) {}

/-- Restore captured lexical source once per queried module. -/
def FileSource.catalog (src : FileSource) (p : Checked) : Catalog :=
  let files := src.toFiles
  let tables := src.tables p
  let names := tables.names
  let modules := tables.modules
  let children := deferredIndex fun _ => do
    let program := (← src.declarations.get).program
    if program.procs.any (ExclusiveSlices.needsWorker false) then Slices.index program else return {}
  let layouts := deferredIndex fun _ => do
    let ls ← frameLayouts p tables (← modules.get)
    return {ls with children,inherited := ← inherited names (← src.declarations.get).program}
  let lexical := fun file => (files.preparedFrames.getD file {}).localScope (files.frameImports.getD file {})
  let scope := fun file _ => do return (lexical file,← layouts.get)
  let docs := indexDocuments files.texts fun file text => do
    let imports := files.frameImports.getD file {}
    let prepared ← files.preparedFrames[file]? <|> do
      guard (!files.names.contains file)
      (Source.standaloneFrame text (some file) imports).toOption
    if prepared.headers.isEmpty then none else
      let snapshot := Surface.Package.FramedText.ofFile text prepared (files.names.getD file {})
      some (LogicalSource.prepare layouts (prepared.localScope imports) file snapshot)
  Catalog.ofProgram p (tables := tables) (scope := scope) fun proc => do
    if ← declaredProvider layouts names p proc then return none
    if Frame.providerForwarder p proc then return none
    withProjection (← children.get) proc fun target lookup => do
      let origin := lookup.origin
      let some doc := docs[origin]?.bind Thunk.get | return none
      LogicalSource.find doc target (lookup.resolve names doc)

abbrev fileCatalog (files : Source.Files) (p : Checked) := (FileSource.of files).catalog p

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

end Vive.Compiler.Correspondence
