-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Load
import Vive.Core.HostOwned
import Vive.Core.Typing.Rules

/-! Admit the source and select its entries independently of the proof
    readers. A provider client retains the catalog built at admission. -/
namespace Vive.Compiler.Coverage
open Core

inductive Evidence where
  | standalone (files : Option Source.Files)
  | client (catalog : Correspondence.Catalog)
  | package (units : List Package.Unit) (sources : List Package.Admitted)

structure FileInput where
  program : Checked
  root : String
  evidence : Evidence

/-- A source provider admitted before parsing the client's imports. -/
structure ProviderSource where
  files : Source.Files
  modules : List Source.Module
  catalog : Surface.Provider.Catalog
  configure : Program → Result Program

def ProviderSource.admit (files : Source.Files) (configure : Program → Result Program := pure) :
    Result ProviderSource := do
  let modules ← files.modules
  let declared ← Frontend.declarations modules
  let catalog ← configure declared.program >>= fun p => Declarations.ofProgram p
  return ⟨files,modules,Surface.Provider.Catalog.ofInterface catalog,configure⟩

/-- Bind an explicit provider to the lexical client closure, then retain
    their authored definitions for the same program checked by the compiler. -/
def ProviderSource.bind (s : ProviderSource) (graph : Surface.ModuleGraph) : Result FileInput := do
  unless graph.frames.isEmpty do
    throw "framed modules bind providers through explicit imports or a project manifest"
  let front ← Surface.Frontend.admit graph (some s.catalog)
  let origin := graph.modules[0]!.path
  let unit ← match front.operations with
    | some ops => do
      let ds ← ops.members.mapM fun u => Correspondence.Frame.operation u origin
      pure {file := some origin,declarations := ds}
    | none => front.lowerModule
  let root := s.files.texts.head!.1
  let checked ← Compiler.check ({unit with dependencies := [root]} :: s.modules) s.configure
  let sources ← Correspondence.clientCatalog s.files front checked
  return ⟨checked,origin,.client sources⟩

def loadFile (path : System.FilePath) (library : Option System.FilePath := none)
    (grants : Option String := none) : IO FileInput := do
  let configure := grants.elim pure HostOwned.bindMetadata
  let files ← Source.load (library.getD path)
  if library.isNone then
    return ⟨← IO.ofExcept (Compiler.fromFiles files configure), files.texts.head!.1, .standalone (some files)⟩
  let provider ← IO.ofExcept (ProviderSource.admit files configure)
  IO.ofExcept (provider.bind (← Surface.ModuleGraph.load path))

private def exported (evidence : Evidence) (origin? : Option String) : String → Bool :=
  match evidence, origin? with
  | .standalone (some files), some root => (files.exportedFiles [root]).contains
  | _, _ => fun path => origin?.all (· == path)

def publicEntry (evidence : Evidence) (origin? : Option String) : CheckedProc → Bool :=
  let visible := exported evidence origin?
  fun q => !q.decl.isPrivate && visible q.decl.origin

def ownedByFile (path : String) (q : CheckedProc) : Bool :=
  q.decl.origin == path

def ownedByPackage (identity : String) (q : CheckedProc) : Bool :=
  (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")

/-- The local runtime bodies in declaration order, including private helpers. -/
def inventoryEntries (p : Checked) (owned : CheckedProc → Bool) : List CheckedProc :=
  p.procs.filter fun q => owned q && Typing.body q && q.decl.params.isEmpty

end Vive.Compiler.Coverage
