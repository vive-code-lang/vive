-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations
import Vive.Surface.Authoring
import Vive.Surface.SyntaxJson
import Vive.Surface.Driver.FileSignature
import Vive.Surface.Driver.Module
import Vive.Surface.Driver.Frame

namespace Vive.Surface.Driver
open Lean _root_.System

private def providerReply [ToJson α] (file : FilePath) : Except String α → IO Json
  | .ok value => pure (toJson value)
  | .error why => throw <| IO.userError (CoreRejection.declarations file why).compress

def request (session? : Option Core.Declarations.Session) (r : Json) : IO Json := do
  let op ← stringField r "operation"
  let path ← stringField r "path"
  let file := FileRequest.read path r
  match op with
  | "entry-path" =>
    let dir := FilePath.mk (← stringField r "directory")
    let selected ← ModuleGraph.entryPath (FilePath.mk path) (project := some dir)
    return toJson (dir / selected).toString
  | "provider-interface" =>
    let within := (r.getObjValAs? Bool "within").toOption.getD false
    providerReply path (← Core.Declarations.queryFile path within session?)
  | "provider-snapshot" | "provider-sources" =>
    let roots := (r.getObjValAs? (List String) "additionalRoots").toOption.getD []
    providerReply path (← Core.Declarations.sourceEnvelope path (op == "provider-snapshot") (roots.map FilePath.mk) session?)
  | "authoring-fragment" =>
    IO.ofExcept <| Authoring.fragment path (← stringField r "source")
    return .null
  | "authoring-parse" | "lex" =>
    let req ← FileRequest.read path r (rootOnly := true)
    if op == "lex" then return .arr <| (← IO.ofExcept (lex req.path.toString req.text 1)).map SyntaxJson.token
    IO.ofExcept <| Authoring.outline req.path.toString req.text
  | "authoring-graph" => Authoring.graph (← file)
  | "authoring-context" => Authoring.context (← file)
  | "parse" => FrameRequest.parse (← file)
  | "signature" => signatures (← file)
  | _ =>
    if op.startsWith "authoring-" then throw <| IO.userError s!"unknown authoring request {op}"
    FrameRequest.handle op (← file)

end Vive.Surface.Driver
