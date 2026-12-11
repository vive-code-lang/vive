-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations
import Vive.Compiler.Opt.ProbeABI
import Vive.Surface.Program
import Vive.Surface.Provider.Inquiry
import Vive.Surface.Operations.TypedUnit
import Vive.Surface.Ownership.Product
import Vive.Surface.Ownership.Reports
import Vive.Surface.SyntaxJson
import Vive.Surface.Authoring.Graph
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Driver.ScalarSignature
import Vive.Surface.Driver.Interface
import Vive.Surface.Driver.Values
import Vive.Surface.Driver.Native
import Vive.Surface.Driver.Frame

namespace Vive.Surface.Driver
open Lean _root_.System

def loadOptions (obj : Json) : IO Program.LoadOptions := do
  let requested := string? obj "profile"
  if let some name := requested then
    unless ["control","readonly-bytes","scalar-0/readonly-bytes","scalar-0/internal-byte-views"].contains name do
      throw <| IO.userError s!"unknown Source profile '{name}'"
  return {
    provider := (string? obj "provider").map FilePath.mk
    providerInterface := field? obj "providerInterface"
    source := string? obj "source"
    files := ← IO.ofExcept <| Authoring.fileOverrides obj
    features := (field? obj "features").getD .null
    providerOptions := (field? obj "providerOptions").getD .null
    profile := requested
  }

def interface (p : Program) (opts : Program.LoadOptions) : Interface := Id.run do
  let root := p.graph.modules[0]!.parsed
  let single := p.graph.modules.size == 1
  let mut names := {}
  for d in root.declarations do
    unless Resolve.isType d.value do continue
    let qualified := root.name.text ++ "." ++ d.name.text
    let name := if p.linked.origins.contains qualified then qualified else d.name.text
    let standalone := match d.value with
      | .domain .. => true
      | .sum .. => !(p.checked.types.alternatives (.named name)).any fun (_,ts) => ts.any p.checked.types.isRecord
      | _ => false
    if d.isPublic || (single && standalone) then names := names.insert name
  return {
    moduleName := root.name.text
    root
    checked := p.checked
    publicNames := p.linked.publicNames
    publicTypes := names
    provider := p.provider
    internalBytes := opts.profile == some "scalar-0/internal-byte-views" ||
      (opts.profile == some "control" && (opts.providerOptions.getObjValAs? Bool "experimentalByteViews").toOption.getD false)
  }

private def outputDir (req : Json) : IO (Option FilePath) := do
  let dir := (string? req "outputDir").orElse fun _ => (field? req "providerOptions").bind (string? · "outputDirectory")
  let some dir := dir | return none
  let dir := (← IO.currentDir) / dir
  let dir ← if ← dir.pathExists then IO.FS.realPath dir else pure dir
  return some dir

private def mode (r : Json) : Except String CallPlan.Mode := do
  let value := (string? r "calls").getD "inline"
  let some m := CallPlan.Mode.parse value | throw s!"unknown call strategy {value}"
  return m

private def productJson (prod : Export.Product) : Json := json <|
  [("core",toJson prod.text),("mappings",.arr prod.mapping),("core_entry",toJson prod.entry)] ++
  prod.selection.toList.map (fun x => ("call_selection",x))

private def exported (p : Program) (api : Interface) (entry : String) (r : Json) (symbol : Option String) : IO Export.Product := do
  let fn ← IO.ofExcept <| api.hostEntry entry
  let input ← IO.ofExcept <| p.exportInput fn.decl.name.text (← outputDir r)
  IO.ofExcept <| Export.produce input (← IO.ofExcept <| mode r) symbol

/-- Call a typed export directly when a bound scalar main cannot carry
    the inputs or the result. -/
private def runCallable (p : Program) (fn : CheckedFunction) (args : Array Json) : IO Json := do
  let types := p.checked.types
  let site := fn.decl.name.toSite
  let inputs ← IO.ofExcept do
    unless args.size == fn.params.size do
      failAt fn.path site "S_INPUT" s!"entry needs {fn.params.size} input values"
    (fn.params.toList.zip args.toList).mapM fun ((name,ty),v) => do
      if ty matches .view _ then
        let .str text := v | failAt fn.path site "S_INPUT" s!"{name} expects a view input"
        return text
      return toString (← bindWord types fn.path site ty v)
  IO.FS.withTempDir fun dir => do
    let input ← IO.ofExcept <| p.exportInput fn.decl.name.text (some (← IO.FS.realPath dir))
    let prod ← IO.ofExcept <| Export.produce input
    let graph ← checkProduct dir prod
    let abi ← IO.ofExcept do
      match Compiler.Opt.ProbeABI.prepare graph {root := prod.entry,inputs} with
      | .ok abi => return abi
      | .error reason => failAt fn.path site "S_INPUT" reason
    let out ← IO.ofExcept <| abi.observeReference graph prod.entry
    let result ← if out.ok then do
      let value ← IO.ofExcept <| observeValue types fn.result out.words
      pure (json [("status","ok"),("value",value)])
    else pure (json [("status","trap")])
    let result := if out.regions.isEmpty then result else result.setObjVal! "mutableBytes" (toJson out.regions)
    return (productJson prod).setObjVal! "observation" result

private def unitExport (p : Program) (entry : String) (r : Json) : IO Json := do
  let root := p.graph.modules[0]!
  let some file := p.providerFile | throw <| IO.userError s!"{root.label}:1:1: S_LIBRARY: typed-unit emission requires a checked Core library"
  let current ← IO.currentDir
  let abs := current / file
  let abs ← if ← abs.pathExists then IO.FS.realPath abs else pure abs
  let to := (← outputDir r).getD current
  let importPath := Program.relativeImport abs to
  let (text,mappings) ← IO.ofExcept <| match p.operations with
    | some ops => ops.emit entry importPath
    | none => do
      let some catalog := p.provider | failAt root.label {line := 1,column := 1} "S_OPERATION" "typed-unit emission requires an admitted Core library"
      Operations.emitDuty p.checked p.providers catalog root.label entry importPath
  return json [("core",text),("mappings",.arr mappings),("core_entry",entry)]

private def exportGroup (p : Program) (api : Interface) (r : Json) : IO Json := do
  let allowProvider := (r.getObjValAs? Bool "allowProvider").toOption.getD false
  if p.operations.isSome || (p.provider.isSome && !allowProvider) then
    throw <| IO.userError s!"{p.graph.modules[0]!.label}:1:1: S_EXPORT_GROUP: select a checked provider for provider-backed exports"
  let entries ← IO.ofExcept <| r.getObjValAs? (Array String) "entries"
  let bundle := (r.getObjValAs? Bool "bundle").toOption.getD false
  let fns ← IO.ofExcept <| entries.mapM (api.hostEntry ·)
  let input ← IO.ofExcept <| p.exportInputs (fns.map (·.decl.name.text)) (← outputDir r)
  let strategy ← IO.ofExcept <| mode r
  let rows ← (entries.zip fns).mapIdxM fun idx (entry,fn) => do
    let sym := input.symbols.getD fn.decl.name.text fn.decl.name.text
    let product ← IO.ofExcept <| Export.produce {input with entry := sym} strategy (if bundle then some s!"bundle_entry_{idx}" else none)
    return (productJson product).mergeObj (json [("entry",toJson entry),("result_width",toJson (p.checked.types.width fn.result)),("api",← IO.ofExcept <| api.api (some entry))])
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
    let emitted ← IO.monoNanosNow
    parses := parses.push (parsed-start)
    checks := checks.push (checked-parsed)
    lowers := lowers.push (emitted-checked)
    declarations := declarations.push count
    instructions := instructions.push (out.declarations.foldl (fun n d => n + d.body.size) 0)
    roots := roots.push p.graph.modules.size
  return json [("parseNs",toJson parses),("loadCheckNs",toJson checks),("lowerNs",toJson lowers),
    ("instructions",toJson instructions),("roots",toJson roots),("declarations",toJson declarations)]

def handle (r : Json) (authoring : String → Json → IO Json) : IO Json := do
  let op ← stringField r "operation"
  if op == "provider-inquiry" then return ← IO.ofExcept <| Provider.inquiry r
  if op.startsWith "authoring-" && op != "authoring-graph" then return ← authoring op r
  let path ← stringField r "path"
  if op == "provider-snapshot" || op == "provider-sources" then
    let file := FilePath.mk path
    let roots := (r.getObjValAs? (List String) "additionalRoots").toOption.getD []
    match ← Core.Declarations.sourceEnvelope file (op == "provider-snapshot") (roots.map FilePath.mk) with
    | .ok envelope => return toJson envelope
    | .error why => throw <| IO.userError (Provider.rejection file why).compress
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
  let path ← if op == "signature" && supplied.isNone then do
    let std ← ModuleGraph.bundledFile path path' opts.files
    pure (std.getD path').toString
  else pure path
  let entry ← match supplied with
    | some text => pure (some text)
    | none => try pure (String.fromUTF8? (← Source.readRegularFile path)) catch _ => pure none
  if let some text := entry then
    if op == "signature" && Source.isPhysicalSource text then
      return ← IO.ofExcept <| frameSignatures (← FrameRequest.capture path text r) (string? r "entry")
    if Source.isPhysicalSource text then return ← FrameRequest.handle path text op r
  if op == "authoring-graph" then return ← authoring op r
  let standalone := (opts.features.getObjValAs? Bool "isolated_failure_scopes").toOption.getD false
  let graph ← ModuleGraph.load path opts.source opts.files standalone (if supplied.isNone then entry else none)
  if !graph.frames.isEmpty then
    let text := graph.modules[0]!.source
    if op == "signature" then
      return ← IO.ofExcept <| frameSignatures (← FrameRequest.capture path text r) (string? r "entry")
    return ← FrameRequest.handle path text op r
  let p ← Program.ofGraph graph opts
  if op == "signature" then return ← IO.ofExcept <| scalarSignatures p (string? r "entry")
  let api := interface p opts
  let entry := (string? r "entry").getD "main"
  match op with
  | "check" =>
    let physical := p.checked.functions.any fun f => f.decl.value matches .function {body := .framed ..,..}
    if physical then
      let unit ← IO.ofExcept p.toFrontend.lowerModule
      let providers ← match p.providerFile with
        | some file => do let docs ← Source.load file; IO.ofExcept docs.modules
        | none => pure []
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
  | "emit-core-unit" => unitExport p entry r
  | "emit-core-export" => return productJson (← exported p api entry r (string? r "exportName"))
  | "owned-product" => return ← IO.ofExcept <| Ownership.Product.report p r
  | "export-group" => exportGroup p api r
  | "measure" => measure path opts p entry r
  | "emit-core" | "run" | "build" =>
    let fn ← IO.ofExcept <| api.hostEntry entry
    let types := p.checked.types
    let args := (r.getObjValAs? (Array Json) "inputs").toOption.getD #[]
    let scalar := types.isScalar fn.result && fn.params.all fun (_,t) => types.isScalar t
    if !scalar then
      if op == "run" && fn.params.all (fun (_,t) => types.isScalar t || (t matches .view _)) then
        return ← runCallable p fn args
      if fn.params.any fun (_,t) => t matches .view _ | .host _ then
        throw <| IO.userError s!"{fn.path}:{fn.decl.name.line}:{fn.decl.name.column}: S_VIEW: use emit-core-export for this entry"
      throw <| IO.userError s!"{fn.path}:{fn.decl.name.line}:{fn.decl.name.column}: S_UNSUPPORTED: fixed-input execution requires a scalar entry; use emit-core-export"
    let words ← IO.ofExcept <| boundWords types fn args
    let bind := fun (dir : FilePath) => IO.ofExcept do
      let input ← p.exportInput fn.decl.name.text (some dir)
      Export.bindWords input words
    if op == "emit-core" then
      let dir := (← outputDir r).getD (← IO.currentDir)
      return productJson (← bind dir)
    IO.FS.withTempDir fun dir => do
      let prod ← bind (← IO.FS.realPath dir)
      let result ← if op == "run" then runCoreIn dir prod types fn.result
        else buildCoreIn dir prod (← stringField r "output") ((string? r "opt").getD "2")
      return (productJson prod).setObjVal! "observation" result
  | _ => throw <| IO.userError s!"unknown native Surface request {op}"

end Vive.Surface.Driver
