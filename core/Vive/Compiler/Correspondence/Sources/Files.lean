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

/-- Use the same file-local preparation as `Source.Files.moduleAt`. -/
def filePreparation (files : Source.Files) (file text : String) : Source.FrameSource :=
  let imports := files.frameImports[file]?
  if imports.isNone && files.names.contains file then {} else
    let saved := imports.bind fun _ => files.preparedFrames[file]?
    (saved <|> (Source.standaloneFrame text (some file) (imports.getD {})).toOption).getD {}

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
  let docs := indexDocuments files.texts fun file text =>
    let prepared := filePreparation files file text
    let lexical := prepared.localScope (files.frameImports.getD file {})
    let body := if prepared.headers.isEmpty then none else
      let snapshot := Surface.Package.FramedText.ofFile text prepared (files.names.getD file {})
      some (LogicalSource.prepare layouts lexical file snapshot)
    (lexical,body)
  let scope := fun file => do
    let some doc := docs[file]? | throw "missing lexical source file"
    return (doc.get.1,← layouts.get)
  let owner : Publisher := {tables,scope,captured := fun _ => true}
  Catalog.ofProgram p (publisher := fun _ => owner) fun proc => do
    if ← declaredProvider layouts names p proc then return none
    if Frame.providerForwarder p proc then return none
    withProjection (← children.get) proc fun target lookup => do
      let origin := lookup.origin
      let some doc := docs[origin]?.bind (·.get.2) | return none
      LogicalSource.find doc target (lookup.resolve names doc)

abbrev fileCatalog (files : Source.Files) (p : Checked) := (FileSource.of files).catalog p

def fileSources (files : Source.Files) (p : Checked) : Sources :=
  (fileCatalog files p).retained

end Vive.Compiler.Correspondence
