-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.IOOrder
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

/-- Project files and overlays take precedence over the compiler's library. -/
def bundledFile (label : String) (project : FilePath) (files : Std.HashMap String String) :
    IO (Option FilePath) := do
  unless label.startsWith "std/" && label.endsWith ".vive" do return none
  if (label.splitOn "/").contains ".." || files.contains label ||
      files.contains project.toString || (← project.pathExists) then return none
  let path := (← IO.appPath).parent.getD "." / "../../.." / label
  if ← path.pathExists then return some (← IO.FS.realPath path)
  return none

/-- The lexical reader keeps the source selected for the parser and
    any independently read disk contents used for freshness checks. -/
def filesystem (entry : FilePath) (source : Option String) (files : Std.HashMap String String)
    (standalone : Bool) (entryRead : Option String) : Traversal.Reader (ExceptT String IO) :=
  let root := entry.parent.getD "."
  let entryLabel := entry.fileName.getD entry.toString
  let resolve := fun atFile (site : Site) label => do
    let logical := root / label
    let actual ← overlayPath logical
    if let some std ← bundledFile label actual files then return std.toString
    unless root.components.isPrefixOf actual.components do
      throwThe String s!"{atFile}:{site.line}:{site.column}: S_IMPORT: module path escapes the entry directory"
    return actual.toString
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
    (standalone := false) (entryRead : Option String := none) : IO ModuleGraph := do
  let requested := (← IO.currentDir) / path
  let entry ← overlayPath requested
  let reader := filesystem entry source files standalone entryRead
  let graph ← IO.ofExcept (← (Traversal.collect reader (entry.fileName.getD entry.toString)).run)
  return {graph with requested}

def capture (g : ModuleGraph) : ModuleCapture := ⟨g.modules[0]!.label,g.logicalFiles⟩

open scoped Traversal in
/-- Replay the same graph and admission rules using the canonical inputs captured on the host. -/
def restore (c : ModuleCapture) (documents : Std.HashMap String String) : Except String ModuleGraph :=
  Traversal.collect (Traversal.captured c documents) c.entry

/-- Recheck bytes and link destinations for the disk-backed portion of the capture. -/
def unchanged (g : ModuleGraph) : IO Bool := do
  if g.disk.isEmpty then return true
  let rootFile := g.modules[0]!
  let dir := (FilePath.mk rootFile.path).parent.getD "."
  try
    let mut seen : Std.HashSet String := {}
    for (label,path) in g.logicalFiles do
      let some original := g.disk[path]? | continue
      let logical := if label == rootFile.label then g.requested.getD (dir/label) else dir/label
      unless (← IO.FS.realPath logical).toString == path do return false
      unless seen.contains path do
        unless String.fromUTF8? (← Source.readRegularFile path) == some original do return false
        seen := seen.insert path
    return true
  catch _ => return false

def single (file text : String) (parsed : ParsedModule) : ModuleGraph :=
  let label := (FilePath.mk file).fileName.getD file
  {root := parsed.name.text, modules := #[⟨file,label,text,parsed⟩], logicalFiles := #[(label,file)]}

end Vive.Surface.ModuleGraph
