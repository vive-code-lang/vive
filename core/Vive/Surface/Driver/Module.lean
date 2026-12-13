-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Graph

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

/-- Resolve source overrides beside the entry. Physical imports and generated
    calls use the same absolute names as the provider catalog. -/
def providerBuffers (entry : FilePath) (files : Std.HashMap String String) :
    IO (Std.HashMap String String) := do
  let dir := entry.parent.getD "."
  let mut buffers := {}
  for (name,text) in files do
    let path ← ModuleGraph.overlayPath (dir / name)
    unless path == entry do buffers := buffers.insert path.toString text
  return buffers

end Vive.Surface.Driver
