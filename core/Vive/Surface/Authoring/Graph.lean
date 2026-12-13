-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import Vive.Surface.Driver.FrameInput

namespace Vive.Surface.Authoring
open Lean _root_.System

/-- Source bytes and all the logical paths that resolved to them. -/
structure CapturedSources where
  capture : ModuleCapture
  texts : Std.HashMap String String
  imports : Json
  standard : Std.HashMap (String × String) String := {}

/-- Use the loader's saved edges. Resolving a symlink again here could
    associate the checked text with a different destination. -/
def CapturedSources.ofFiles (files : Source.Files) (providers : List String) : CapturedSources := Id.run do
  let root := FilePath.mk files.texts.head!.1
  let dir := root.parent.getD "."
  let label := root.fileName.getD ""
  let mut links := #[(label,root.toString)]
  let mut standard : Std.HashMap (String × String) String := {}
  for (path,src) in files.texts do
    let imports := files.importsAt path src
    let owner := files.preambles[path]?.bind (·.owner?)
    for (dep,target) in imports do
      let (name,requested) := Source.importPath path owner dep
      let logical := Source.relativeImport requested dir
      links := links.push (logical,target)
      if dep.standard then standard := standard.insert (logical,target) name
    if path == root.toString then
      for target in providers do
        links := links.push (Source.relativeImport target dir,target)
  return ⟨⟨label,links⟩,Std.HashMap.ofList files.sourceTexts,toJson (files.preambles[root.toString]!.items.map (·.name)),standard⟩

def CapturedSources.filesJson (s : CapturedSources) (lib : FilePath) : Json :=
  .arr <| s.capture.logicalFiles.map fun (logical,path) =>
    let row := Json.mkObj [("logical",toJson logical),("path",toJson path),("source",toJson (s.texts.get! path))]
    if let some label := s.standard[(logical,path)]? then
      row.setObjVal! "library" (toJson (lib / label).toString)
    else row

/-- Body inspection also works before a faulty body has been repaired. -/
def graph (req : Driver.FileRequest) : IO Json := do
  let (files,providers) ← Driver.FrameRequest.capture req
  let sources := CapturedSources.ofFiles files providers
  let lib ← ModuleGraph.library
  let outline ← IO.ofExcept (Authoring.outline req.path.toString req.text)
  return Json.mkObj [("profile","frame"),("root",outline),("files",sources.filesJson lib),
    ("moduleRoots",toJson files.moduleRoots),("capture",toJson sources.capture)]

end Vive.Surface.Authoring
