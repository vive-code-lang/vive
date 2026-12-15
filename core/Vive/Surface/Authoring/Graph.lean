-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Syntax
import Vive.Surface.Driver.FrameInput

namespace Vive.Surface.Authoring
open Lean _root_.System

/-- A dotted import and a quoted path can select the same physical file. -/
structure CapturedPath where
  logical : String
  target : String
  library? : Option String
  deriving DecidableEq, Hashable

structure CapturedSources where
  providers : List String
  paths : Array CapturedPath
  texts : Std.HashMap String String
  imports : Json

/-- If a local spelling or target occupies a standard module's label, show
    the installed file relative to the client. Keep its requested library
    path for freshness checks. -/
private def labelStandardPaths (dir : FilePath) (paths : Array CapturedPath) : Array CapturedPath := Id.run do
  unless paths.any (·.library?.isSome) do return paths
  let mut localPaths : Std.HashSet String := {}
  for p in paths do
    if p.library?.isNone then
      let name := mkFilePath ((FilePath.mk p.logical).components.filter fun part => part != "." && part != "")
      localPaths := (localPaths.insert (dir / name).toString).insert p.target
  return paths.map fun p =>
    if p.library?.isSome && localPaths.contains (dir / p.logical).toString then
      {p with logical := Source.relativeImport p.target dir}
    else p

/-- Use the loader's saved edges. Resolving a symlink again here could
    associate the checked text with a different destination. -/
def CapturedSources.ofFiles (files : Source.Files) (providers : List String) : CapturedSources := Id.run do
  let root := FilePath.mk files.texts.head!.1
  let dir := root.parent.getD "."
  let label := root.fileName.getD ""
  let mut paths : Array CapturedPath := #[⟨label,root.toString,none⟩]
  for (path,src) in files.texts do
    let imports := files.importsAt path src
    let owner := files.preambles[path]?.bind (·.owner?)
    for (dep,target) in imports do
      let standard := if dep.standard then some dep.label else none
      let logical := standard.getD (Source.relativeImport (Source.importPath path owner dep).2 dir)
      paths := paths.push ⟨logical,target,standard⟩
    if path == root.toString then
      for target in providers do
        paths := paths.push ⟨Source.relativeImport target dir,target,none⟩
  paths := labelStandardPaths dir (Analysis.unique paths.toList).toArray
  let imports := files.preambles[root.toString]!.items.map (·.name)
  return ⟨providers,paths,Std.HashMap.ofList files.sourceTexts,toJson imports⟩

/-- Keep the selected command roots with the actual import targets and bytes. -/
def CapturedSources.reply (s : CapturedSources) : IO Json := do
  let lib ← ModuleGraph.library
  let rows := s.paths.map fun ⟨logical,path,standard⟩ =>
    let row := Json.mkObj [("logical",toJson logical),("path",toJson path),("source",toJson (s.texts.get! path))]
    standard.elim row fun name => row.setObjVal! "library" (toJson (lib / name).toString)
  return Json.mkObj [("files",.arr rows),("imports",s.imports),("providers",toJson s.providers)]

/-- Body inspection also works before a faulty body has been repaired. -/
def graph (req : Driver.FileRequest) : IO Json := do
  let (files,providers) ← Driver.FrameRequest.capture req
  let sources := CapturedSources.ofFiles files providers
  let outline ← IO.ofExcept (Authoring.outline req.path.toString req.text)
  return (← sources.reply).mergeObj (Json.mkObj [("profile","frame"),("root",outline)])

end Vive.Surface.Authoring
