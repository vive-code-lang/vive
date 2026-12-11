-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
import Vive.Source.Paths
import Vive.Surface.ModuleGraph.Traversal
import ViveSourceIO

namespace Vive.Surface.ModuleGraph
open _root_.System

private def readDocument (path : FilePath) (label : String) (atFile : String) (site : Site) : IO String := do
  let contents ← try Source.readRegularFile path catch err =>
    return ← IO.ofExcept (failAt atFile site "S_IMPORT" s!"cannot read module {label}: {err}")
  let some text := String.fromUTF8? contents | IO.ofExcept (failAt atFile site "S_IMPORT" "module source must be UTF-8")
  return text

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

/-- The lexical reader keeps the source selected for the parser and
    any independently read disk contents used for freshness checks. -/
def filesystem (entry : FilePath) (source : Option String) (files : Std.HashMap String String)
    (standalone : Bool) (entryRead : Option String) (root := entry.parent.getD ".")
    (entryLabel := entry.fileName.getD entry.toString) : Traversal.Reader (ExceptT String IO) :=
  let resolve := fun atFile (site : Site) label => do
    let logical := root / label
    let actual ← overlayPath logical
    unless root.components.isPrefixOf actual.components do
      throwThe String s!"{atFile}:{site.line}:{site.column}: S_IMPORT: module path escapes the entry directory"
    unless files.contains logical.toString do
      if let some std ← bundledFile label actual files true then return std
    return {path := actual.toString : ResolvedFile}
  let read := fun atFile site label actual => do
    let supplied := files[label]? <|> files[(root / label).toString]? <|> files[actual]?
    let replacement := if label == entryLabel then source else none
    if let some text := supplied then return ⟨replacement.getD text,none⟩
    if let some text := replacement then
      if !(← (FilePath.mk actual).pathExists) then return ⟨text,none⟩
    let original ← match entryRead with
      | some text => if label == entryLabel then pure text else readDocument actual label atFile site
      | none => readDocument actual label atFile site
    return ⟨replacement.getD original,some original⟩
  ⟨resolve,read,standalone⟩

open scoped Vive.Analysis.IOOrder in
/-- Load and parse a lexical import closure. An editor or another source loader may supply
    a complete file overlay; those inputs belong to that caller rather than the filesystem. -/
def load (path : FilePath) (source : Option String := none) (files : Std.HashMap String String := {})
    (standalone := false) (entryRead : Option String := none) (project : Option FilePath := none) : IO ModuleGraph := do
  let requested := (← IO.currentDir) / path
  let entry ← overlayPath requested
  let root := project.getD (entry.parent.getD ".")
  let label := project.elim (entry.fileName.getD entry.toString) (Source.relativeImport entry)
  let reader := filesystem entry source files standalone entryRead root label
  let graph ← IO.ofExcept (← (Traversal.collect reader label).run)
  return {graph with requested}

/-- Recheck bytes and link destinations for the disk-backed portion of the capture. -/
def unchanged (g : ModuleGraph) : IO Bool := do
  if g.disk.isEmpty then return true
  let rootFile := g.modules[0]!
  let root := Source.labelRoot rootFile.path rootFile.label
  let reader := filesystem rootFile.path none {} false none root rootFile.label
  try
    let mut seen : Std.HashSet String := {}
    for (label,path) in g.logicalFiles do
      let some original := g.disk[path]? | continue
      let current ← if label == rootFile.label then
        pure (← IO.FS.realPath (g.requested.getD rootFile.path)).toString
      else pure (← IO.ofExcept (← (reader.resolve rootFile.label rootFile.parsed.name.toSite label).run)).path
      unless current == path do return false
      unless seen.contains path do
        unless String.fromUTF8? (← Source.readRegularFile path) == some original do return false
        seen := seen.insert path
    return true
  catch _ => return false

end Vive.Surface.ModuleGraph
