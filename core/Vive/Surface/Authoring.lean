-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Graph
import Vive.Surface.Authoring.Frames

namespace Vive.Surface.Authoring
open Lean

private def enabled (obj : Json) (key : String) := (obj.getObjValAs? Bool key).toOption.getD false

private def query (obj : Json) : Except String ContextQuery := do
  let entry ← obj.getObjValAs? String "entry"
  return {
    entry, expand := (obj.getObjValAs? (Array String) "expand").toOption.getD #[],
    dependencies := enabled obj "dependencies", structured := enabled obj "context"}

/-- File revisions and publication belong to the editor; admission and source locations use the shared frontend. -/
def context (req : Driver.FileRequest) : IO Json := do
  let q ← IO.ofExcept (query req.options)
  let input ← Driver.FrameRequest.load req
  let files := CapturedSources.ofFiles input.files input.providers
  let value ← IO.ofExcept (frameContext input files q)
  let lib ← ModuleGraph.library
  return (value.setObjVal! "files" (files.filesJson lib)).setObjVal! "imports" files.imports

end Vive.Surface.Authoring
