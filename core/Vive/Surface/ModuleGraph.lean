-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
import Vive.Source.Paths
import Vive.Identifier
import Vive.Source.PathLiteral
import Vive.Surface.ModuleGraph.Capture
import ViveSourceIO

namespace Vive.Surface.ModuleGraph
open _root_.System

/-- Keep higher-priority missing candidates and a selected symbolic link with their target. -/
structure ResolvedFile where
  path : String
  redirects : List String := []

def ResolvedFile.record (r : ResolvedFile) (aliases : Array (String × String)) (selected := r.path) :=
  r.redirects.foldl (fun acc name => acc.push (name,selected)) aliases

/-- A proposed file may not exist yet; resolve its existing ancestors to enforce the entry directory. -/
partial def overlayPath (path : FilePath) : IO FilePath := do
  if ← path.pathExists then return ← IO.FS.realPath path
  let some p := path.parent | return path
  let some n := path.fileName | return path
  if p == path then return path
  return (← overlayPath p) / n

structure Libraries where
  core : FilePath
  surface : FilePath

/-- An interpreter or a private build can supply a checkout-style library tree.
    Otherwise find the bundled sources beside the compiler installation. -/
def libraries : IO Libraries := do
  if let some dir ← IO.getEnv "VIVE_LIBRARY_ROOT" then
    let root ← IO.FS.realPath dir
    return ⟨root / "core",root / "surface"⟩
  let build := ((← IO.appDir).parent.getD ".").parent.getD "."
  let core := build.parent.getD "."
  let root := if build.fileName == some ".lake" then core.parent.getD "." else core
  return ⟨core,root / "surface"⟩

def standardLabel (label : String) : Bool :=
  label.startsWith "std/" && label.endsWith ".vive" && !(label.splitOn "/").contains ".."

def Libraries.paths (lib : Libraries) (label : String) (lexical : Bool) : List FilePath :=
  if lexical then [lib.surface / label,lib.core / label] else [lib.core / label]

/-- Project files and overlays take precedence. A value import looks for
    the module with the matching dotted name before trying the Core library. -/
def bundledFile (label : String) (project : FilePath) (files : Std.HashMap String String)
    (lexical := false) : IO (Option ResolvedFile) := do
  unless standardLabel label do return none
  if files.contains label || files.contains project.toString || (← project.pathExists) then return none
  let mut redirects := []
  for path in (← libraries).paths label lexical do
    if ← path.pathExists then
      let selected ← IO.FS.realPath path
      if selected != path then redirects := path.toString :: redirects
      return some ⟨selected.toString,redirects.reverse⟩
    redirects := path.toString :: redirects
  return none

def entryLabel (name : String) : String :=
  if name.startsWith "std." && !name.endsWith ".vive" &&
      (name.splitOn ".").all (Identifier.valid · true) then name.replace "." "/" ++ ".vive"
  else if name.startsWith "std/" then Source.PathLiteral.fileName name
  else name

/-- A direct command can name a standard module exactly as a caller imports
    it. Dotted names use lexical lookup, and file paths use Core lookup. -/
def resolveEntry (path : FilePath) (files : Std.HashMap String String := {})
    (project : Option FilePath := none) : IO ResolvedFile := do
  let name := path.toString
  let label := entryLabel name
  unless standardLabel label do return {path := name}
  let lexical := name.startsWith "std." && label != name
  let dir ← project.elim IO.currentDir pure
  if lexical && (files.contains name || (← (dir / path).pathExists)) then return {path := name}
  let target := dir / label
  let original := if lexical then [(dir / path).toString] else []
  let some file ← bundledFile label target files lexical | return ⟨label,original⟩
  return {file with redirects := original ++ target.toString :: file.redirects}

def entryPath (path : FilePath) (files : Std.HashMap String String := {})
    (project : Option FilePath := none) : IO FilePath := do
  return FilePath.mk (← resolveEntry path files project).path

end Vive.Surface.ModuleGraph
