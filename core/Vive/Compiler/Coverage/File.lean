-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage
import Vive.Compiler.Load
import Vive.Core.HostOwned

namespace Vive.Compiler.Coverage
open Core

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

def FileInput.query (input : FileInput) (args : List String) : Result JsonOutput.Value := do
  let ⟨p,root,evidence⟩ := input
  if args == ["--typing"] then return declaredTyping p
  let owned := ownedByFile root
  if args == ["--entries"] then return ← inventory p owned evidence
  let some name := args.head? | report p none (some root) evidence
  let mut key := name
  if evidence matches .standalone _ then
    let q ← p.procedure name
    unless owned q || publicEntry evidence (some root) q do
      throw s!"procedure '{name}' is outside the public interface of '{root}'"
  if evidence matches .client _ then
    let candidates := p.procs.filter fun q => owned q && (q.decl.name == name || q.decl.sourceName == name)
    let [entry] := candidates | throw s!"unknown or ambiguous Surface entry '{name}'"
    key := entry.decl.name
  if args == [name,"--waits"] then return ← waits p key
  report p (some key) (some root) evidence

private structure Options where
  query : List String := []
  library : Option System.FilePath := none
  metadata : Option System.FilePath := none

private def parse (opts : Options) : List String → Option Options
  | [] =>
    if opts.query.length ≤ 1 || opts.query matches [_, "--waits"] then some opts else none
  | "--core-library" :: file :: rest =>
    if opts.library.isSome then none else parse {opts with library := some file} rest
  | "--host-types" :: file :: rest =>
    if opts.metadata.isSome then none else parse {opts with metadata := some file} rest
  | ["--core-library"] | ["--host-types"] => none
  | key :: rest => parse {opts with query := opts.query ++ [key]} rest

def file (path : System.FilePath) (args : List String) : IO UInt32 := do
  let some opts := parse {} args | IO.eprintln usage; return 2
  let grants ← opts.metadata.mapM IO.FS.readFile
  let input ← loadFile path opts.library grants
  IO.println (← IO.ofExcept (input.query opts.query)).compress
  return 0

end Vive.Compiler.Coverage
