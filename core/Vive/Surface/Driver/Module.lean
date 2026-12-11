-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import Vive.Surface.Authoring.Graph
import Vive.Surface.Driver.Interface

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

/-- Decode the same source and provider overlays for admission and authoring. -/
def moduleOptions (obj : Json) : Except String Program.LoadOptions := do
  return {
    providers := ← providerFiles obj
    providerInterface := field? obj "providerInterface"
    source := string? obj "source"
    files := ← Authoring.fileOverrides obj
    features := (field? obj "features").getD .null
    providerOptions := (field? obj "providerOptions").getD .null
    profile := string? obj "profile"
  }

def interface (p : Program) (opts : Program.LoadOptions) : Interface := Id.run do
  let root := p.graph.modules[0]!.parsed
  let single := p.graph.modules.size == 1
  let mut names := {}
  for d in root.declarations do
    unless Resolve.isType d.value do continue
    let qualified := root.name.text ++ "." ++ d.name.text
    let name := if p.linked.origins.contains qualified then qualified else d.name.text
    let standalone := match d.value with
      | .domain .. => true
      | .sum .. => !(p.checked.types.alternatives (.named name)).any fun (_,ts) => ts.any p.checked.types.isRecord
      | _ => false
    if d.isPublic || (single && standalone) then names := names.insert name
  return {
    moduleName := root.name.text
    root
    checked := p.checked
    publicNames := p.linked.publicNames
    publicTypes := names
    provider := p.provider
    internalBytes := opts.profile == some "scalar-0/internal-byte-views" ||
      (opts.profile == some "control" && (opts.providerOptions.getObjValAs? Bool "experimentalByteViews").toOption.getD false)
  }

end Vive.Surface.Driver
