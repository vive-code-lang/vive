-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Authoring.Graph
import Vive.Surface.Authoring.Context
import Vive.Surface.Authoring.Frames
import Vive.Surface.Driver.Module

namespace Vive.Surface.Authoring
open Lean

private def enabled (obj : Json) (key : String) := (obj.getObjValAs? Bool key).toOption.getD false

private def query (obj : Json) : Except String ContextQuery := do
  let entry ← obj.getObjValAs? String "entry"
  return {
    entry, expand := (obj.getObjValAs? (Array String) "expand").toOption.getD #[],
    dependencies := enabled obj "dependencies", structured := enabled obj "context",
    fullSource := enabled obj "full_source"}

private def reply (selected : Except String Json) : IO Json := do
  match selected with
  | .ok value => return value
  | .error err =>
    if err.startsWith "E_ENTRY: " then return Json.mkObj [("selection_error",toJson (err.drop 9))]
    throw <| IO.userError err

private def frameContext (input : Driver.FrameRequest.Input) (files : CapturedSources)
    (q : ContextQuery) : Except String Json := do
  let frames ← checkedFrames input files q.structured
  let desc ← frames.describe input.name q
  return Json.mkObj [("profile","frame"),("description",desc)]

/-- File revisions and publication belong to the editor; admission and source locations use the shared frontend. -/
def request (operation : String) (obj : Json) : IO Json := do
  if operation == "authoring-operations" then
    let provider ← IO.ofExcept <| Provider.Catalog.ofJson (← IO.ofExcept <| obj.getObjVal? "providerInterface")
    for name in (← IO.ofExcept <| obj.getObjValAs? (Array String) "entries") do
      discard <| IO.ofExcept (Operations.project provider name)
    return Json.null
  if operation != "authoring-context" then return ← parseRequest operation obj
  let path ← Driver.stringField obj "path"
  let options ← IO.ofExcept (Driver.moduleOptions obj)
  let text ← Source.Snapshot.fetch path (options.source.elim options.files (options.files.insert path)) none
  let q ← IO.ofExcept (query obj)
  let input ← Driver.FrameRequest.load path text obj
  let files := input.sources
  let value ← reply (frameContext input files q)
  let lib ← ModuleGraph.libraries
  return (value.setObjVal! "files" (files.filesJson lib)).setObjVal! "imports" files.imports

end Vive.Surface.Authoring
