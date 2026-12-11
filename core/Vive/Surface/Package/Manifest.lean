-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Reexports
import Vive.Surface.Package.Manifest.Declarations
import Vive.Source.Module

/-! Acquire files in manifest order. Each successful read supplies
    its canonical path and text to the same declaration collector. -/
namespace Vive.Surface.Package
open Lean

structure ModuleSpec where
  name : String
  «interface» : Option String := none
  core : Option (List String) := none
  surface : Option (List String) := none
  deriving FromJson

def ModuleSpec.owner (spec : ModuleSpec) (identity : String) : Interface :=
  {package := identity,name := spec.name,path := "vive.toml"}

namespace Manifest

def readFile (overlay : Std.HashMap String String) (root : System.FilePath) (identity file : String) : IO (String × String) := do
  let path := root / file
  let canonical ← ModuleGraph.overlayPath path
  unless canonical.toString.startsWith (root.toString ++ "/") do
    throw (IO.userError s!"{path}: source lies outside package {identity}")
  let contents ← (overlay[canonical.toString]?).elim (IO.FS.readFile canonical) pure
  return (canonical.toString,contents)

structure PhysicalFiles where
  text : Std.HashMap String (String × String)
  headers : Std.HashMap String Frame.Callables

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

structure Files where
  disks : Std.HashSet String
  units : Array InputFile := #[]
  paths : Array String := #[]
  frameCalls : Std.HashMap String Frame.Callable := {}

def Files.path (f : Files) (root : System.FilePath) (file canonical : String) :=
  {f with paths := f.paths.push (root / file).toString |>.push canonical}

def Files.receive (f : Files) (incoming : Incoming) : Files :=
  let owner := incoming.catalog
  let calls := match incoming.calls with
    | none => f.frameCalls
    | some names => names.own.fold (fun cls n c => cls.insert (memberName owner.package owner.name n) c) f.frameCalls
  {f with disks := f.disks.insert incoming.unit.disk, units := f.units.push incoming.unit, frameCalls := calls}

structure Draft where
  catalog : Interface
  files : Files

structure Access (m : Type → Type) where
  root : System.FilePath
  identity : String
  read : String → m (String × String)
  physical : PhysicalFiles

structure Registry where
  names : Std.HashSet String := {}
  modules : Array Interface := #[]
  files : Files

def Registry.scope (r : Registry) (dep : Scope) := r.modules.foldl (fun s m => s.add m true) dep

def Registry.finish (r : Registry) (dep : Scope) : Result Inputs := do
  let (scope,modules) ← closeExports (r.scope dep) r.modules
  return ⟨scope,modules,r.files.units,r.files.paths,r.files.frameCalls⟩

variable {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]

def checked : Result α → m α
  | .ok x => pure x
  | .error msg => throw (IO.userError msg)

def readInterface (reader : Access m) (spec : ModuleSpec) (files : Files) : m Draft := do
  let owner := spec.owner reader.identity
  let some file := spec.interface | return ⟨owner,files⟩
  let (path,text) ← reader.read file
  return ⟨← checked (signature owner file text),files.path reader.root file path⟩

def readUnit (reader : Access m) (isSurface : Bool) (draft : Draft) (file : String) : m Draft := do
  if draft.files.disks.contains file then throw (IO.userError s!"{reader.identity}: duplicate source {file}")
  let (path,text) ← if isSurface then reader.read file else pure reader.physical.text[file]!
  let unit ← if isSurface then checked (surface draft.catalog file path text)
    else pure (core draft.catalog file text reader.physical.headers[path]!)
  return ⟨unit.catalog,(draft.files.path reader.root file path).receive unit⟩

def loadModule (reader : Access m) (spec : ModuleSpec) (files : Files) : m Draft := do
  let decl ← readInterface reader spec files
  let core ← (spec.core.getD []).foldlM (readUnit reader false) decl
  let all ← (spec.surface.getD []).foldlM (readUnit reader true) core
  return ⟨← checked (complete all.catalog all.files.units),all.files⟩

def enroll (reader : Access m) (acc : Registry) (spec : ModuleSpec) : m Registry := do
  if acc.names.contains spec.name then throw (IO.userError s!"{reader.identity}: duplicate module {spec.name}")
  let unit ← loadModule reader spec acc.files
  return ⟨acc.names.insert spec.name,acc.modules.push unit.catalog,unit.files⟩

def load (reader : Access m) (ordinary : List String) (specs : List ModuleSpec) (dep : Scope) : m Inputs := do
  let result ← specs.foldlM (enroll reader) {files := {disks := Std.HashSet.ofList ordinary}}
  checked (result.finish dep)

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
