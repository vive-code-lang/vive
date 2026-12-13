-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Source.Module

namespace Vive.Surface.Driver
open Lean _root_.System

/-- Only an omitted selector requests the default entry or the whole file. -/
def selectedEntry (r : Json) : IO (Option String) :=
  match field? r "entry" with
  | none => pure none
  | some (.str name) => pure (some name)
  | some _ => IO.ofExcept <| failAt "<source>" (Site.atPosition 1 1) "S_ENTRY"
      "entry must be a string"

def callEntry (r : Json) : IO String := do
  return (← selectedEntry r).getD "main"

/-- Emitted imports are relative to the destination, or to the working directory for stdout. -/
def outputDir (r : Json) : IO FilePath := do
  let cwd ← IO.currentDir
  match string? r "outputDir" with
  | some path => ModuleGraph.overlayPath (cwd / path)
  | none => pure cwd

def providerFiles (obj : Json) : Except String (List FilePath) := do
  let some files := field? obj "providerFiles" | return []
  return (← fromJson? (α := List String) files).map FilePath.mk

private def fileOverrides (obj : Json) : Except String (Std.HashMap String String) := do
  let some fileData := field? obj "files" | return {}
  (← fileData.getObj?).foldM (fun (files : Std.HashMap String String) name value =>
    return files.insert name (← value.getStr?)) {}

/-- One root text and absolute dependency overlay for file and editor queries. -/
structure FileRequest where
  path : FilePath
  entry : FilePath
  text : String
  files : Std.HashMap String String
  options : Json

def FileRequest.read (name : String) (r : Json) (rootOnly := false) : IO FileRequest := do
  let files ← IO.ofExcept (fileOverrides r)
  let source ← (field? r "source").mapM fun v => IO.ofExcept v.getStr?
  let requested := FilePath.mk name
  let direct := source <|> files[name]? <|> requested.fileName.bind (files[·]?)
  -- Dotted names keep their installed origin even when their text is edited.
  let path ← if direct.isSome && !name.startsWith "std." then pure requested
    else ModuleGraph.entryPath requested files
  if rootOnly then
    if let some text := direct then return ⟨path,path,text,{},r⟩
  let absolute := (← IO.currentDir) / path
  let entry ← ModuleGraph.overlayPath absolute
  let dir := entry.parent.getD "."
  let mut text? := direct <|> files[path.toString]? <|> files[absolute.toString]? <|> files[entry.toString]?
  let mut buffers := {}
  for (key,edit) in files do
    let target ← ModuleGraph.overlayPath (dir / key) dir
    if target != entry then buffers := buffers.insert target.toString edit
    else if text?.isNone && path == requested then text? := some edit
  let text ← text?.elim (Source.Snapshot.fetch path {} none) pure
  return ⟨path,entry,text,buffers,r⟩

end Vive.Surface.Driver
