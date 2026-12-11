-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Files
import Vive.Compiler.Coverage.FileScope
import Vive.Compiler.Coverage.Provider
import Vive.Compiler.Package.Admitted
import Vive.Core.Typing.Signature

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

/-- Retain the authored definitions of the client and its linked providers. -/
def ProviderSource.bind (s : ProviderSource) (graph : Surface.ModuleGraph) : Result FileInput := do
  let c ← s.link graph
  let sources ← Correspondence.clientCatalog s.files c.front c.program
  return ⟨c.program,graph.modules[0]!.path,.client sources⟩

def FileInput.admit (files : Source.Files) (configure : Program → Result Program := pure) : Result FileInput := do
  let src := Correspondence.FileSource.of files
  let checked ← src.check configure
  return ⟨checked,files.texts.head!.1,.standalone (some src)⟩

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
