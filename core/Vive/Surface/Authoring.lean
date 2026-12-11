-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Authoring.Graph
import Vive.Surface.Authoring.Sites
import Vive.Surface.Ownership.Reports
import Vive.Surface.Authoring.Context
import Vive.Surface.Authoring.Frames
import Vive.Surface.Driver.Module

namespace Vive.Surface.Authoring
open Lean

private def sources (p : Program) (names : Thunk Resolve.Names) : Sources :=
  let documents := Analysis.toMapArray p.graph.modules fun u =>
    (u.label,Thunk.mk fun _ => Document.ofString u.source)
  let origin? : String → Option Origin := fun name => do
    let names := names.get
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

private def query (obj : Json) : Except String ContextQuery := do
  let entry ← obj.getObjValAs? String "entry"
  return {
    entry, expand := (obj.getObjValAs? (Array String) "expand").toOption.getD #[],
    dependencies := enabled obj "dependencies", structured := enabled obj "context",
    fullSource := enabled obj "full_source"}

private def selectContext (p : Program) (obj : Json) (q : ContextQuery)
    (frames? : Option CheckedFrames := none) : Except String Json := do
  let names := Thunk.mk fun _ => Resolve.Names.collect p.graph
  let q := q.resolve (valueSelector p names)
  let q := if let some frames := frames? then q.resolve frames.selector else q
  let selected := p.checked.functions.filter (·.decl.name.text == q.entry)
  let internalBytes := Driver.string? obj "profile" == some "control"
  let sourceProfile := Ownership.checkedSourceProfile p (if internalBytes then "control" else "readonly-bytes")
  let profile := if frames?.any (·.members.contains q.entry) then "frame"
                 else (p.operations.map (·.profile)).getD (Driver.profile selected internalBytes)
  let mut answer := Json.mkObj [("profile",toJson profile),("source_profile",toJson sourceProfile)]
  if let some authority := Ownership.scopeAuthority p then answer := answer.setObjVal! "authority" authority
  unless q.structured || q.fullSource do return answer
  let docs := sources p names
  let mut fullFacts := Json.mkObj []
  if let some ops := p.operations then
    let (desc,facts) ← operationContext docs ops q
    answer := answer.setObjVal! "description" desc
    fullFacts := facts
  else
    let (description,hostRoots) ← describe docs p.checked q frames?
    let hs ← Driver.hostSchemasFor p.provider hostRoots
    answer := answer.setObjVal! "description" (if hs.isEmpty then description else description.setObjVal! "hosts" (.arr hs))
    if q.fullSource then
      let roots := p.checked.functions.flatMap fun f => f.params.filterMap fun (_,t) =>
        match t with | .host n => some n | _ => none
      let hs ← Driver.hostSchemasFor p.provider roots
      unless hs.isEmpty do fullFacts := fullFacts.setObjVal! "hosts" (.arr hs)
  if q.fullSource then answer := answer.setObjVal! "source_context" fullFacts
  return answer

private def reply (selected : Except String Json) : IO Json := do
  match selected with
  | .ok value => return value
  | .error err =>
    if err.startsWith "E_ENTRY: " then return Json.mkObj [("selection_error",toJson (err.drop 9))]
    throw <| IO.userError err

private def frameContext (input : Driver.FrameRequest.Input) (files : CapturedSources)
    (obj : Json) (q : ContextQuery) : Except String Json := do
  let frames ← checkedFrames input files q.structured
  if let some p := input.values? then
    return ← selectContext {toFrontend := p} obj q (some frames)
  let (desc,_) ← describe {moduleName := input.name} {types := {}, functions := #[]}
    (q.resolve frames.selector) (some frames)
  return Json.mkObj [("profile","frame"),("description",desc)]

/-- The selected bodies and file list come from the same admission, including
    a value-only entry file that imports a place procedure. -/
private def snapshotContext (path : String) (obj : Json) (options : Program.LoadOptions)
    (session? : Option Core.Declarations.Session) : IO Json := do
  let text ← Driver.stringField obj "source"
  let q ← IO.ofExcept (query obj)
  let source ← Driver.FileInput.read path options (some text)
  let select := do
    if let .modules graph := source then
      if graph.frames.isEmpty then
        let prog ← Program.ofGraph graph options session?
        return (selectContext prog obj q,CapturedSources.ofGraph prog.graph)
    let input ← Driver.FrameRequest.load path source obj
    let files := input.sources
    return (frameContext input files obj q,files)
  let (answer,files) ← select
  let value ← reply answer
  let lib ← ModuleGraph.libraries
  return (value.setObjVal! "files" (files.filesJson lib)).setObjVal! "imports" files.imports

/-- File revisions and publication belong to the editor; admission and source locations use the shared frontend. -/
def request (operation : String) (obj : Json) (session? : Option Core.Declarations.Session := none) : IO Json := do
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
      ((Driver.string? obj "sourceName").getD unit.label) (obj.getObjValAs? (Nat × Nat) "focus").toOption
  reply (selectContext prog obj (← IO.ofExcept (query obj)))

end Vive.Surface.Authoring
