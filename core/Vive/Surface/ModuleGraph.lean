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

/-- Find a proposed file through its existing ancestors. Sibling edits
    can reuse the entry's resolved parent when the leaf does not exist. -/
partial def overlayPath (path : FilePath) (resolvedDir? : Option FilePath := none) : IO FilePath := do
  if resolvedDir? == some path then return path
  if ← path.pathExists then return ← IO.FS.realPath path
  let some p := path.parent | return path
  let some n := path.fileName | return path
  if p == path then return path
  return (← overlayPath p resolvedDir?) / n

/-- Source checkouts and the installed wheel each have one standard library. -/
def library : IO FilePath := do
  if let some dir ← IO.getEnv "VIVE_LIBRARY_ROOT" then return (← IO.FS.realPath dir) / "core"
  let build := ((← IO.appDir).parent.getD ".").parent.getD "."
  return build.parent.getD "."

def standardLabel (label : String) : Bool :=
  label.startsWith "std/" && label.endsWith ".vive" && !(label.splitOn "/").contains ".."

def entryLabel (name : String) : String :=
  if name.startsWith "std." && !name.endsWith ".vive" &&
      (name.splitOn ".").all (Identifier.valid · true) then name.replace "." "/" ++ ".vive"
  else if name.startsWith "std/" then Source.PathLiteral.fileName name
  else name

/-- A dotted standard name belongs to the installation, including at
    the command line. An explicit file path can select a local copy. -/
def resolveEntry (path : FilePath) (files : Std.HashMap String String := {})
    (project : Option FilePath := none) : IO ResolvedFile := do
  let name := path.toString
  let label := entryLabel name
  unless standardLabel label do return {path := name}
  let mut redirects := []
  unless name.startsWith "std." do
    let dir ← project.elim IO.currentDir pure
    let target := dir / label
    if files.contains label || files.contains target.toString || (← target.pathExists) then
      return {path := label}
    redirects := [target.toString]
  let requested := (← library) / label
  let selected ← overlayPath requested
  if selected != requested then redirects := requested.toString :: redirects
  return ⟨selected.toString,redirects⟩

def entryPath (path : FilePath) (files : Std.HashMap String String := {})
    (project : Option FilePath := none) : IO FilePath := do
  return FilePath.mk (← resolveEntry path files project).path

end Vive.Surface.ModuleGraph
