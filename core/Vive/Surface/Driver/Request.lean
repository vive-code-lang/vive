-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations
import Vive.Compiler.HostCall
import Vive.Surface.Provider.Inquiry
import Vive.Surface.SyntaxJson
import Vive.Surface.Driver.FileSignature
import Vive.Surface.Driver.Values
import Vive.Surface.Driver.Module
import Vive.Surface.Driver.Native
import Vive.Surface.Driver.Frame

namespace Vive.Surface.Driver
open Lean _root_.System

private def providerReply [ToJson α] (file : FilePath) : Except String α → IO Json
  | .ok value => pure (toJson value)
  | .error why => throw <| IO.userError (CoreRejection.declarations file why).compress

def handle (r : Json) (authoring : String → Json → IO Json)
    (session? : Option Core.Declarations.Session := none) : IO Json := do
  let op ← stringField r "operation"
  if op == "provider-inquiry" then return ← IO.ofExcept <| Provider.inquiry r
  if op.startsWith "authoring-" && op != "authoring-graph" then return ← authoring op r
  let path ← stringField r "path"
  if op == "entry-path" then
    let dir := FilePath.mk (← stringField r "directory")
    let selected ← ModuleGraph.entryPath (FilePath.mk path) (project := some dir)
    return toJson (dir / selected).toString
  if op == "provider-interface" then
    let file := FilePath.mk path
    let within := (r.getObjValAs? Bool "within").toOption.getD false
    return ← providerReply file (← Core.Declarations.queryFile file within session?)
  if op == "provider-snapshot" || op == "provider-sources" then
    let file := FilePath.mk path
    let roots := (r.getObjValAs? (List String) "additionalRoots").toOption.getD []
    return ← providerReply file (← Core.Declarations.sourceEnvelope file (op == "provider-snapshot") (roots.map FilePath.mk) session?)
  let opts ← IO.ofExcept (moduleOptions r)
  let path' := FilePath.mk path
  let supplied := opts.source <|> opts.files[path]? <|> (path'.fileName.bind (opts.files[·]?))
  let path ← if supplied.isNone then FilePath.toString <$> ModuleGraph.entryPath path' opts.files else pure path
  let supplied := supplied <|> opts.files[path]?
  let mapped := field? r "includeMap" != some (.bool false)
  let source ← Source.Snapshot.fetch path (supplied.elim opts.files (opts.files.insert path)) none
  if op == "lex" then return .arr <| (← IO.ofExcept (lexFrame path source 1)).map SyntaxJson.token
  if op == "parse" then return ← FrameRequest.parse path source r
  if op == "signature" then return ← signatures path source r
  FrameRequest.handle path source op r mapped

end Vive.Surface.Driver
