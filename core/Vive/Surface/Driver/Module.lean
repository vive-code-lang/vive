-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Graph

namespace Vive.Surface.Driver
open Lean _root_.System

/-- Only an omitted selector defaults to the program's main entry. -/
def callEntry (r : Json) : IO String :=
  match field? r "entry" with
  | none => pure "main"
  | some (.str name) => pure name
  | some _ => IO.ofExcept <| failAt "<source>" (Site.atPosition 1 1) "S_ENTRY"
      "entry must be a string. Omit it to select main."

/-- Emitted imports are relative to the destination, or to the working directory for stdout. -/
def outputDir (r : Json) : IO FilePath := do
  let dir := (string? r "outputDir").orElse fun _ => (field? r "providerOptions").bind (string? · "outputDirectory")
  let cwd ← IO.currentDir
  match dir with
  | some path => ModuleGraph.overlayPath (cwd / path)
  | none => pure cwd

def providerFiles (obj : Json) : Except String (List FilePath) := do
  let providers ← match field? obj "providerFiles" with
    | some files => fromJson? files
    | none => pure (string? obj "provider").toList
  return providers.map FilePath.mk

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
