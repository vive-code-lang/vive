-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Graph
import Vive.Surface.Authoring.Sites
import Vive.Surface.Ownership.Reports
import Vive.Surface.Authoring.Context
import Vive.Surface.Authoring.Frames
import Vive.Surface.Driver.Module

namespace Vive.Surface.Authoring
open Lean

private def sources (p : Program) (names : Resolve.Names) : Sources :=
  let documents := Std.HashMap.ofList <| p.graph.modules.toList.map fun u =>
    (u.label,Thunk.mk fun _ => Document.ofString u.source)
  let origin? : String → Option Origin := fun name => do
    if p.operations.isSome then
      let root := names.modules.get! names.root
      let decl ← root.declarations[name]?
      return ⟨root.unit.label,decl.isPublic,decl⟩
    let origin ← p.linked.origins[name]?
    let decl ← (names.modules.get! origin.moduleName).declarations[origin.name]?
    return ⟨origin.label,origin.public,decl⟩
  ⟨p.graph.root,fun file => documents[file]?.map Thunk.get,origin?,p.graph.modules.size>1⟩

private def enabled (obj : Json) (key : String) := (obj.getObjValAs? Bool key).toOption.getD false

/-- Keep selectors from earlier replies stable. A caller can also use
    a visible import alias exactly as it appears in the source. -/
private def valueSelector (p : Program) (names : Thunk Resolve.Names) (name : String) : String := Id.run do
  if p.linked.origins.contains name || !name.contains '.' then return name
  let ns := names.get
  let scope := ns.modules.get! ns.root
  let .ok (owner,n,some _) := Resolve.member ns scope ((Site.atPosition 1 1).token name) | return name
  return ns.canonical owner.unit.parsed.name.text n false

private def selectContext (p : Program) (obj : Json) : Except String Json := do
  let names := Thunk.mk fun _ => Resolve.Names.collect p.graph
  let selector := valueSelector p names
  let entry := selector (← obj.getObjValAs? String "entry")
  let expand := ((obj.getObjValAs? (Array String) "expand").toOption.getD #[]).map selector
  let details := enabled obj "context"
  let full := enabled obj "full_source"
  let selected := p.checked.functions.filter (·.decl.name.text == entry)
  let internalBytes := Driver.string? obj "profile" == some "control"
  let sourceProfile := Ownership.checkedSourceProfile p (if internalBytes then "control" else "readonly-bytes")
  let profile := (p.operations.map (·.profile)).getD (Driver.profile selected internalBytes)
  let mut answer := Json.mkObj [("profile",toJson profile),("source_profile",toJson sourceProfile)]
  if let some authority := Ownership.scopeAuthority p then answer := answer.setObjVal! "authority" authority
  unless details do return answer
  let docs := sources p names.get
  let mut fullFacts := Json.mkObj []
  if let some ops := p.operations then
    let desc ← operationContext docs ops entry expand
    answer := answer.setObjVal! "description" desc
    if full then
      let all ← operationContext docs ops entry (ops.members.map (·.name.text))
      fullFacts := Json.mkObj [("operation_contracts", ← all.getObjVal? "functions"),("omitted_functions",toJson 0)]
  else
    let (description,hostRoots) ← describe docs p.checked entry expand (enabled obj "dependencies")
    let hs ← Driver.hostSchemasFor p.provider hostRoots
    answer := answer.setObjVal! "description" (if hs.isEmpty then description else description.setObjVal! "hosts" (.arr hs))
    if full then
      let roots := p.checked.functions.flatMap fun f => f.params.filterMap fun (_,t) =>
        match t with | .host n => some n | _ => none
      let hs ← Driver.hostSchemasFor p.provider roots
      unless hs.isEmpty do fullFacts := fullFacts.setObjVal! "hosts" (.arr hs)
  if full then answer := answer.setObjVal! "source_context" fullFacts
  return answer

private def reply (selected : Except String Json) : IO Json := do
  match selected with
  | .ok value => return value
  | .error err =>
    if err.startsWith "E_ENTRY: " then return Json.mkObj [("selection_error",toJson (err.drop 9))]
    throw <| IO.userError err

/-- The file list and the selected bodies must describe the same admission.
    For mixed modules, check physical declarations before projecting value bodies. -/
private def snapshotContext (path : String) (obj : Json) (options : Program.LoadOptions)
    (session? : Option Provider.Session) : IO Json := do
  let text ← Driver.stringField obj "source"
  let (answer,files) ← if Source.isPhysicalSource text then do
    let input ← Driver.FrameRequest.load path text obj
    let files := input.sources
    let entry ← Driver.stringField obj "entry"
    let scope ← IO.ofExcept <| input.files.callScope input.root.file.get!
    if frameEntry input scope entry then
      let expand := (obj.getObjValAs? (Array String) "expand").toOption.getD #[]
      pure (frameContext input scope files entry expand (enabled obj "dependencies"), files)
    else
      let graph ← IO.ofExcept <| ModuleGraph.restore files.capture files.texts
      pure (selectContext (← Program.ofGraph graph options session?) obj,files)
  else do
    let prog ← Program.loadWith path options (session? := session?)
    pure (selectContext prog obj, CapturedSources.ofGraph prog.graph)
  let value ← reply answer
  let lib ← ModuleGraph.libraries
  return (value.setObjVal! "files" (files.filesJson lib)).setObjVal! "imports" files.imports

/-- File revisions and publication belong to the editor; admission and source locations use the shared frontend. -/
def request (operation : String) (obj : Json) (session? : Option Provider.Session := none) : IO Json := do
  if operation == "authoring-operations" then
    let provider ← IO.ofExcept <| Provider.Catalog.ofJson (← IO.ofExcept <| obj.getObjVal? "providerInterface")
    for name in (← IO.ofExcept <| obj.getObjValAs? (Array String) "entries") do
      discard <| IO.ofExcept (Operations.project provider name)
    return Json.null
  if operation != "authoring-context" && operation != "authoring-sites" then return ← parseRequest operation obj
  let path ← Driver.stringField obj "path"
  let options ← IO.ofExcept (Driver.moduleOptions obj)
  if enabled obj "snapshot" then return ← snapshotContext path obj options session?
  let prog ← if let some topology := Driver.field? obj "capture" then do
    let captured ← IO.ofExcept <| fromJson? topology
    Program.ofGraph (← IO.ofExcept <| ModuleGraph.restore captured options.files) options session?
  else Program.loadWith path options (session? := session?)
  if operation == "authoring-sites" then
    let unit := prog.graph.modules[0]!
    let mut names := {}
    for (n,org) in prog.linked.origins.toList do
      if unit.label == org.label then names := names.insert org.name n
    return sites unit.parsed prog.checked prog.ownership names (Driver.string? obj "entry")
      ((Driver.string? obj "sourceName").getD unit.label)
  reply (selectContext prog obj)

end Vive.Surface.Authoring
