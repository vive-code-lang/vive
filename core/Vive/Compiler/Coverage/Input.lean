-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Coverage.FileScope
import Vive.Core.HostOwned
import Vive.Core.Result.Attach
import Vive.Core.Typing.Rules

/-! Admit the source and select its entries independently of the proof
    readers. A provider client retains the catalog built at admission. -/
namespace Vive.Compiler.Coverage
open Core

inductive Evidence where
  | standalone (source : Option Correspondence.FileSource)
  | client (catalog : Correspondence.Catalog)
  | package (units : List Package.Unit) (sources : List Package.Admitted)

structure FileInput where
  program : Checked
  root : String
  evidence : Evidence

/-- A source provider admitted before parsing the client's imports. -/
structure ProviderSource where
  files : Correspondence.FileSource
  modules : List Source.Module
  loaded : files.toFiles.modules = .ok modules
  catalog : Surface.Provider.Catalog
  configure : Program → Result Program

def ProviderSource.admit (files : Source.Files) (configure : Program → Result Program := pure) :
    Result ProviderSource := do
  let src := Correspondence.FileSource.of files
  let ⟨modules,loaded⟩ ← Result.attach src.parsed.get
  let declared ← Frontend.declarations modules
  let catalog ← configure declared.program >>= fun p => Declarations.ofProgram p
  return ⟨src,modules,loaded,Surface.Provider.Catalog.ofInterface catalog,configure⟩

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

def FileInput.admit (files : Source.Files) (configure : Program → Result Program := pure) : Result FileInput := do
  let src := Correspondence.FileSource.of files
  let checked ← src.parsed.get.bind fun modules => Compiler.check modules configure
  return ⟨checked,files.texts.head!.1,.standalone (some src)⟩

def loadFile (path : System.FilePath) (library : Option System.FilePath := none)
    (grants : Option String := none) : IO FileInput := do
  let configure := grants.elim pure HostOwned.bindMetadata
  let files ← Source.load (library.getD path)
  if library.isNone then
    return ← IO.ofExcept (FileInput.admit files configure)
  let provider ← IO.ofExcept (ProviderSource.admit files configure)
  IO.ofExcept (provider.bind (← Surface.ModuleGraph.load path))

def publicEntry (evidence : Evidence) (origin? : Option String) : CheckedProc → Bool :=
  match evidence with
  | .standalone src? => fileExports (src?.map (·.toFiles)) origin?
  | _ => fileExports none origin?

def ownedByPackage (identity : String) (q : CheckedProc) : Bool :=
  (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")

/-- The local runtime bodies in declaration order, including private helpers. -/
def inventoryEntries (p : Checked) (owned : CheckedProc → Bool) : List CheckedProc :=
  p.procs.filter fun q => owned q && Typing.body q && q.decl.params.isEmpty

end Vive.Compiler.Coverage
