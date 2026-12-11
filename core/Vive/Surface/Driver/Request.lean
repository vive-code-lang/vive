-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations
import Vive.Compiler.HostCall
import Vive.Surface.Provider.Inquiry
import Vive.Surface.Operations.TypedUnit
import Vive.Surface.Ownership.Product
import Vive.Surface.Ownership.Reports
import Vive.Surface.SyntaxJson
import Vive.Surface.Driver.FileSignature
import Vive.Surface.Driver.Values
import Vive.Surface.Driver.Module
import Vive.Surface.Driver.Native
import Vive.Surface.Driver.Frame

namespace Vive.Surface.Driver
open Lean _root_.System

def loadOptions (obj : Json) : IO Program.LoadOptions := do
  if let some name := string? obj "profile" then
    unless ["control","readonly-bytes","scalar-0/readonly-bytes","scalar-0/internal-byte-views"].contains name do
      throw <| IO.userError s!"unknown Source profile '{name}'"
  IO.ofExcept (moduleOptions obj)

private def mode (r : Json) : Except String CallPlan.Mode := do
  let value := (string? r "calls").getD "inline"
  let some m := CallPlan.Mode.parse value | throw s!"unknown call strategy {value}"
  return m

private def exported (p : Program) (api : Interface) (entry : String) (r : Json) (symbol : Option String) : IO Export.Product := do
  let fn ← IO.ofExcept <| api.hostEntry entry
  let input ← IO.ofExcept <| p.exportInput fn.decl.name.text (some (← outputDir r))
  IO.ofExcept <| Export.produce input (← IO.ofExcept <| mode r) symbol

/-- Call a typed export directly when a bound scalar main cannot carry
    the inputs or the result. -/
private def runCallable (r : Json) (p : Program) (fn : CheckedFunction) (args : Array Json)
    (buffers : Std.HashMap String String) : IO Json := do
  let types := p.checked.types
  let target := ValueEntry.ofFunction fn
  let inputs ← IO.ofExcept <| target.bind types args
  let input ← IO.ofExcept <| p.exportInput fn.decl.name.text (some (← IO.currentDir))
  let prod ← IO.ofExcept <| Export.produce input
  let graph ← checkProduct prod buffers
  let result ← IO.ofExcept <| target.run types graph prod.entry inputs
  return executionJson r prod result

private def unitExport (p : Program) (entry : String) (r : Json) (mapped : Bool) : IO Json := do
  let root := p.graph.modules[0]!
  if p.providerFiles.isEmpty then
    throw <| IO.userError s!"{root.label}:1:1: S_LIBRARY: typed-unit emission requires a checked Core library"
  let to ← outputDir r
  let mut out : Export.Document := {mapped}
  for file in p.providerFiles do
    let abs ← if ← file.pathExists then IO.FS.realPath file else pure file
    out := out.line ("import " ++ Source.PathLiteral.render (Program.relativeImport abs to))
  let preamble := out.line ""
  let doc ← IO.ofExcept <| match p.operations with
    | some ops => (ops.member entry).map (·.emit preamble)
    | none => do
      let some catalog := p.provider | failAt root.label {line := 1,column := 1} "S_OPERATION" "typed-unit emission requires an admitted Core library"
      Operations.emitDuty p.checked p.providers catalog root.label entry preamble
  return documentJson (Operations.unitName entry) doc

private def exportGroup (p : Program) (api : Interface) (r : Json) (mapped : Bool) : IO Json := do
  let allowProvider := (r.getObjValAs? Bool "allowProvider").toOption.getD false
  if p.operations.isSome || (p.provider.isSome && !allowProvider) then
    throw <| IO.userError s!"{p.graph.modules[0]!.label}:1:1: S_EXPORT_GROUP: select a checked provider for provider-backed exports"
  let entries ← IO.ofExcept <| r.getObjValAs? (Array String) "entries"
  let bundle := (r.getObjValAs? Bool "bundle").toOption.getD false
  let fns ← IO.ofExcept <| entries.mapM (api.hostEntry ·)
  let input ← IO.ofExcept <| p.exportInputs (fns.map (·.decl.name.text)) (some (← outputDir r))
  let strategy ← IO.ofExcept <| mode r
  let rows ← (entries.zip fns).mapIdxM fun idx (entry,fn) => do
    let sym := input.symbols.getD fn.decl.name.text fn.decl.name.text
    let product ← IO.ofExcept <| Export.produce {input with entry := sym} strategy (if bundle then some s!"bundle_entry_{idx}" else none)
    return (productJson product mapped).mergeObj (json [("entry",toJson entry),("result_width",toJson (p.checked.types.width fn.result)),("api",← IO.ofExcept <| api.api (some entry))])
  return json [("entries",.arr rows),("bindings",json (p.providers.toList.map fun (n,plan) => (n,plan.toJson)))]

@[noinline] private def parseCount (docs : Array UnitSource) : Except String Nat := do
  let mut count := 0
  for d in docs do count := count + (← parseModule d.label d.source).declarations.size
  return count

private def measure (path : FilePath) (opts : Program.LoadOptions) (original : Program) (entry : String) (r : Json) : IO Json := do
  let rounds := (r.getObjValAs? Nat "rounds").toOption.getD 1
  let mut parses := #[]
  let mut checks := #[]
  let mut lowers := #[]
  let mut coreBytes := #[]
  let mut instructions := #[]
  let mut roots := #[]
  let mut declarations := #[]
  for _ in [:rounds] do
    let start ← IO.monoNanosNow
    let count ← IO.ofExcept <| parseCount original.graph.modules
    let parsed ← IO.monoNanosNow
    let p ← Program.loadWith path opts
    let checked ← IO.monoNanosNow
    let out ← exported p (interface p opts) entry r (string? r "exportName")
    let product := productJson out
    let emitted ← IO.monoNanosNow
    let bytes := (← stringField product "core").utf8ByteSize
    coreBytes := coreBytes.push bytes
    parses := parses.push (parsed-start)
    checks := checks.push (checked-parsed)
    lowers := lowers.push (emitted-checked)
    declarations := declarations.push count
    instructions := instructions.push (out.declarations.foldl (fun n d => n + d.body.size) 0)
    roots := roots.push p.graph.modules.size
  return json [("parseNs",toJson parses),("loadCheckNs",toJson checks),("lowerNs",toJson lowers),
    ("coreBytes",toJson coreBytes),("instructions",toJson instructions),("roots",toJson roots),("declarations",toJson declarations)]

private def providerReply [ToJson α] (file : FilePath) : Except String α → IO Json
  | .ok value => pure (toJson value)
  | .error why => throw <| IO.userError (CoreRejection.declarations file why).compress

/-- Native line tables use the resolved files and original worker names.
    Portable Core emission keeps the module labels. -/
private def debugInput (p : Program) (input : Export.Input) : Export.Input := Id.run do
  let paths := Std.HashMap.ofList p.graph.logicalFiles.toList
  let locate := fun (line : Source.Line) => {line with file := line.file.map fun f => paths.getD f f}
  let mut names : Std.HashMap String String := {}
  for (name,symbol) in input.symbols do
    if let some origin := p.linked.origins[name]? then names := names.insert symbol origin.name
  let procedures := input.procedures.map fun d =>
    {d with sourceName? := names[Export.nameOf d]?, header := locate d.header, body := d.body.map locate}
  return {input with procedures, index := none}

private def handleValues (path op : String) (r : Json) (opts : Program.LoadOptions)
    (graph : ModuleGraph) (session? : Option Core.Declarations.Session) (mapped : Bool) : IO Json := do
  let buffers ← providerBuffers (FilePath.mk graph.modules[0]!.path) opts.files
  let p ← Program.ofGraph graph {opts with providerBuffers := buffers} session?
  if op == "signature" then return ← IO.ofExcept <| scalarSignatures p (string? r "entry")
  let api := interface p opts
  match op with
  | "check" =>
    let physical := p.checked.functions.any fun f => f.decl.value matches .function {body := .framed ..,..}
    if physical then
      let unit ← IO.ofExcept p.toFrontend.lowerModule
      let providers ← if p.providerFiles.isEmpty then pure [] else do
        let docs ← Source.loadRoots p.providerFiles buffers.toList
        IO.ofExcept docs.modules
      discard <| IO.ofExcept (Compiler.check (unit :: providers))
    let functions := p.operations.elim p.checked.functions.size (·.members.size)
    let privateProfile := p.operations.map (·.profile) |>.filter (· != "private-operation-forwarding")
    return json ([("status",toJson "checked"),("profile",toJson (profile p.checked.functions api.internalBytes)),
      ("functions",toJson functions),("core_admission",toJson (if physical then "checked" else "not-run"))] ++ privateProfile.toList.map fun s => ("private_unit_profile",toJson s))
  | "api" => return ← IO.ofExcept <| api.api (string? r "entry")
  | "inspect" =>
    let result ← IO.ofExcept <| api.inspect ((r.getObjValAs? Bool "observations").toOption.getD false)
    return (result.mergeObj (Ownership.scopeInspection p)).mergeObj <| json [("providers",json (p.providers.toList.map fun (n,plan) => (n,plan.toJson))),
      ("owner_types",json (p.checked.types.ownerTypes.toList.map fun (n,ty) => (n,toJson ty)))]
  | "emit-core-unit" => unitExport p (← callEntry r) r mapped
  | "emit-core-export" => return productJson (← exported p api (← callEntry r) r (string? r "exportName")) mapped
  | "owned-product" => return ← IO.ofExcept <| Ownership.Product.report p r
  | "export-group" => exportGroup p api r mapped
  | "measure" => measure path opts p (← callEntry r) r
  | "emit-core" | "run" | "build" =>
    let fn ← IO.ofExcept <| api.hostEntry (← callEntry r)
    let types := p.checked.types
    let args ← IO.ofExcept <| inputResult fn.path fn.decl.name.toSite (requestInputs r)
    let scalar := types.isScalar fn.result && fn.params.all fun (_,t) => types.isScalar t
    if !scalar then
      if op == "run" && fn.params.all (fun (_,t) => Ownership.copyableMatchField types t || (t matches .view _)) then
        return ← runCallable r p fn args buffers
      if fn.params.any fun (_,t) => t matches .view _ | .host _ then
        throw <| IO.userError s!"{fn.path}:{fn.decl.name.line}:{fn.decl.name.column}: S_VIEW: use emit-core-export for this entry"
      throw <| IO.userError s!"{fn.path}:{fn.decl.name.line}:{fn.decl.name.column}: S_UNSUPPORTED: fixed-input execution requires a scalar entry; use emit-core-export"
    let words ← IO.ofExcept <| boundWords types fn args
    let dir ← if op == "emit-core" then outputDir r else IO.currentDir
    let input ← IO.ofExcept <| p.exportInput fn.decl.name.text (some dir)
    let debug := if op == "build" then debugInfo? r else none
    let input := if debug.isSome then debugInput p input else input
    let prod ← IO.ofExcept <| Export.bindWords input words (if debug.any (·.stepping) then .shared else .inline)
    if op == "emit-core" then return productJson prod mapped
    let checked ← checkExecutableProduct prod buffers
    let result ← if op == "run" then IO.ofExcept (runCore checked types fn.result)
      else buildCore checked r
    return executionJson r prod result
  | _ => throw <| IO.userError s!"unknown native Surface request {op}"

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
  if op == "parse" || op == "lex" then
    let text ← match string? r "source" with
      | some text => pure text
      | none => do
        let bytes ← Source.readRegularFile path
        let some text := String.fromUTF8? bytes | throw <| IO.userError s!"{path}:1:1: S_PARSE: source is not UTF-8"
        pure text
    if Source.isPhysicalSource text then
      if op == "lex" then return .arr <| (← IO.ofExcept (lexFrame path text 1)).map SyntaxJson.token
      return ← FrameRequest.parse path text r
    return ← IO.ofExcept <| if op == "parse" then SyntaxJson.parseTree path text else SyntaxJson.lexed path text
  let opts ← loadOptions r
  let path' := FilePath.mk path
  let supplied := opts.source <|> opts.files[path]? <|> (path'.fileName.bind (opts.files[·]?))
  let path ← if supplied.isNone then FilePath.toString <$> ModuleGraph.entryPath path' opts.files else pure path
  let supplied := supplied <|> opts.files[path]?
  let mapped := field? r "includeMap" != some (.bool false)
  let source ← FileInput.read path opts supplied
  if let .modules graph := source then
    if op == "authoring-graph" && !graph.frames.contains graph.root then
      return Authoring.graphJson graph (← ModuleGraph.libraries)
    if graph.frames.isEmpty then return ← handleValues path op r opts graph session? mapped
  if op == "signature" then return ← mixedSignatures path source r
  FrameRequest.handle path source op r mapped

end Vive.Surface.Driver
