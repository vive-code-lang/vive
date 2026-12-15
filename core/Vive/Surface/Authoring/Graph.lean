-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import Vive.Surface.Driver.FrameInput

namespace Vive.Surface.Authoring
open Lean _root_.System

/-- A dotted import and a quoted path can select the same physical file. -/
structure CapturedPath where
  logical : String
  target : String
  installed : Bool
  deriving DecidableEq, Hashable

structure CapturedSources where
  entry : String
  paths : Array CapturedPath
  texts : Std.HashMap String String
  imports : Json

def CapturedSources.capture (s : CapturedSources) : ModuleCapture :=
  ⟨s.entry, s.paths.map fun p => (p.logical,p.target)⟩

/-- Use the loader's saved edges. Resolving a symlink again here could
    associate the checked text with a different destination. -/
def CapturedSources.ofFiles (files : Source.Files) (providers : List String) : CapturedSources := Id.run do
  let root := FilePath.mk files.texts.head!.1
  let dir := root.parent.getD "."
  let label := root.fileName.getD ""
  let mut paths : Array CapturedPath := #[⟨label,root.toString,false⟩]
  for (path,src) in files.texts do
    let imports := files.importsAt path src
    let owner := files.preambles[path]?.bind (·.owner?)
    for (dep,target) in imports do
      let installed := dep.standard
      let logical := if installed then dep.label else
        Source.relativeImport (Source.importPath path owner dep).2 dir
      paths := paths.push ⟨logical,target,installed⟩
    if path == root.toString then
      for target in providers do
        paths := paths.push ⟨Source.relativeImport target dir,target,false⟩
  paths := (Analysis.unique paths.toList).toArray
  return ⟨label,paths,Std.HashMap.ofList files.sourceTexts,toJson (files.preambles[root.toString]!.items.map (·.name))⟩

private def CapturedSources.filesJson (s : CapturedSources) (lib : FilePath) : Json :=
  .arr <| s.paths.map fun ⟨logical,path,installed⟩ =>
    let row := Json.mkObj [("logical",toJson logical),("path",toJson path),("source",toJson (s.texts.get! path))]
    if installed then row.setObjVal! "library" (toJson (lib / logical).toString)
    else row

/-- Keep the selected command roots with the actual import targets and bytes. -/
def CapturedSources.reply (s : CapturedSources) (providers : List String) : IO Json := do
  return Json.mkObj [("files",s.filesJson (← ModuleGraph.library)),
    ("imports",s.imports),("providers",toJson providers)]

/-- Body inspection also works before a faulty body has been repaired. -/
def graph (req : Driver.FileRequest) : IO Json := do
  let (files,providers) ← Driver.FrameRequest.capture req
  let sources := CapturedSources.ofFiles files providers
  let outline ← IO.ofExcept (Authoring.outline req.path.toString req.text)
  return (← sources.reply providers).mergeObj <|
    Json.mkObj [("profile","frame"),("root",outline),("capture",toJson sources.capture)]

end Vive.Surface.Authoring
