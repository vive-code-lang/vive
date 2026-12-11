-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Manifest.Traversal
import Vive.Source.Module

/-! Read canonical package paths, editor buffers and physical headers.
    The same manifest traversal enrolls each acquired declaration. -/
namespace Vive.Surface.Package
open Lean

namespace Manifest

def readFile (overlay : Std.HashMap String String) (root : System.FilePath) (identity file : String) : IO (String × String) := do
  let path := root / file
  let canonical ← ModuleGraph.overlayPath path
  unless canonical.toString.startsWith (root.toString ++ "/") do
    throw (IO.userError s!"{path}: source lies outside package {identity}")
  let contents ← (overlay[canonical.toString]?).elim (IO.FS.readFile canonical) pure
  return (canonical.toString,contents)

def physicalFiles (identity : String) (read : String → IO (String × String)) (specs : List ModuleSpec)
    (choices : Source.Implementations) (overlay : Std.HashMap String String)
    (templates : Frame.DeclarationFamilies := {}) (deps : Scope := {}) : IO PhysicalFiles := do
  let mut text := {}
  let mut sources := []
  for spec in specs do
    for disk in spec.core.getD [] do
      let src ← read disk
      text := text.insert disk src
      sources := src :: sources
  let locals := specs.flatMap fun spec => [spec.name,(spec.owner identity).qualifiedName]
  let modules := deps.names.fold (fun seen n _ => seen.insert n) (Std.HashSet.ofList locals)
  return ⟨text,← Source.declarationHeaders sources choices overlay templates modules⟩

end Manifest

/-- Parse each manifest unit once, with the authority of its declaring module. Both
    the lexical and canonical file names enter the incremental cache's input set. -/
def inputFiles (root : System.FilePath) (identity : String) (ordinary : List String)
    (specs : List ModuleSpec) (external : List Json) (choices : Source.Implementations := {})
    (overlay : Std.HashMap String String := {}) (templates : Frame.DeclarationFamilies := {}) : IO Inputs := do
  let root ← IO.FS.realPath root
  let dep ← Manifest.checked (Manifest.dependencies external)
  let read := Manifest.readFile overlay root identity
  let physical ← Manifest.physicalFiles identity read specs choices overlay templates dep
  Manifest.load ⟨root,identity,read,physical⟩ ordinary specs dep

end Vive.Surface.Package
