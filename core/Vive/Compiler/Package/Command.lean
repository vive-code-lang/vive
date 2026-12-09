-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Together
import Vive.Compiler.Package.Replacements
import Vive.Compiler.Package.MemoFile
import Vive.Compiler.Package.Reference
import Vive.JsonInput
import Vive.Surface.Package.Signature
import Vive.Surface.Driver.FrameSignature

namespace Vive.Compiler.Package
open Lean Core

/-- Logical APIs are read from the normally admitted root package header. -/
structure SignatureRequest where
  identity : String
  logical : Json
  entry : Option String := none
  templates : Surface.Package.Templates := []
  deriving FromJson

/-- An archive includes its dependencies. Report only this package's
    published templates, using the same spelling as a source query. -/
def SignatureRequest.report (r : SignatureRequest) : Result Json := do
  let published ← readTemplates r.templates
  let rows : Surface.Package.Templates := published.filterMap fun (key,f) => do
    guard (!f.assembly && f.file.startsWith (r.identity ++ "/"))
    let name ← Source.templateName? key f
    guard (r.entry.all (· == name))
    return (name,f)
  let report ← if !rows.isEmpty && r.entry.isSome then do
      -- Template names are unqualified. Still check all required definitions.
      discard (Surface.Package.signatureModules r.logical)
      Surface.Driver.signatureReport r.identity none #[]
    else Surface.Package.callableSignatures r.identity r.logical r.entry
  return Surface.Driver.withTemplates report rows (fun _ => "package")

structure EditRequest extends SourceRequest where
  edits : String
  allowLocalRenaming : Bool := false
  explain : Bool := false
  deriving FromJson

structure RunRequest where
  packages : List String
  root : String
  inputs : List String
  entryRanges : List WordContract := []
  byteFiles : Option (List (String × String)) := none
  deriving FromJson

structure DataRequest where
  packages : List String
  root : String
  size : Nat
  byteFiles : Option (List (String × String)) := none
  deriving FromJson

private def read [FromJson α] (file : String) : IO α := do
  IO.ofExcept (fromJson? (← JsonInput.readFile file))

def readByteFiles (files : Option (List (String × String))) : IO BytePayloads := do
  let mut bytes : BytePayloads := {}
  for (name,path) in files.getD [] do
    bytes := bytes.insert name (← IO.FS.readBinFile path).data
  return bytes

/-- An importer of an opaque worker needs the nominals in its frame. It does
    not need the local places or callees of the already checked body. -/
private partial def typeNames (names : Std.HashSet String) : Ty → Std.HashSet String
  | .named n ts => ts.foldl typeNames (names.insert n)
  | .host (.record n) | .host (.slice (.record n)) => names.insert n
  | .view _ t | .array _ t | .destinations t | .destination t | .cell t | .buf t | .compact t | .ref t | .slice t | .slots t =>
    typeNames names t
  | _ => names

private def interfaceTypes (u : Unit) : List String := Id.run do
  let mut names := {}
  for m in u.members do
    for s in m.signature.args do names := typeNames names s.ty
  for r in u.records do
    for f in r.fields do names := typeNames names f.ty
    for t in r.anchor.toList do names := typeNames names t
    for (_,slots) in r.vtable do
      for (t,_) in slots do names := typeNames names t
  for (_,row) in u.methods do
    for (ts,_) in row.targets do names := ts.foldl typeNames names
    for (t,_) in row.receivers do names := typeNames names t
    for (_,f) in row.families do names := f.associated.foldl typeNames names
  for r in u.records do names := names.erase r.name
  return names.toList

def renderOne (recipe : Recipe) (headers : ProviderHeaders) (policy : RenderPolicy := {}) :
    Result (NativeFiles × List (String × Nat)) := do
  let p ← render recipe headers policy
  let split := p.inline?.bind fun h => p.host?.map fun w => (h.symbol,w.publicHeader.utf8ByteSize)
  return (p.files,split.toList)

def renderRequest (input : Json) (headers : ProviderHeaders := {}) (policy : RenderPolicy := {}) :
    Result (NativeFiles × List (String × Nat)) := do
  match input with
  | .arr _ => renderStateWithSplits (← fromJson? input) headers policy
  | _ => renderOne (← fromJson? input) headers policy

/-- An encoded recipe stores the words of each source instruction. The
    in-process path supplies exactly the fields the package reader returns. -/
def Recipe.reopened (r : Recipe) : Recipe :=
  let openBody := fun (b : Body) =>
    {b with decl := {b.decl with body := b.decl.body.map fun l => {l with content := .text l.words}}}
  {r with bodies := r.bodies.map openBody, inlineBodies := r.inlineBodies.map openBody,
          initializers? := r.initializers?.map fun c => {c with bodies := c.bodies.map openBody}}

/-- Placement belongs to the final link. The same policy applies whether
    the recipe comes from a recent plan or from disk. -/
private instance : FromJson RenderPolicy where
  fromJson? j := do
    let protect ← j.getObjValAs? (List String) "protect"
    let entries ← j.getObjValAs? (List (String × List String)) "inlineWorkers"
    let workers := entries.map fun (name,selected) => (name,Std.HashSet.ofList selected)
    let frames ← j.getObjValAs? (List (String × List Nat)) "frames"
    let rows ← j.getObjValAs? (List (String × (String × Bool))) "rows"
    let sourceMembers := (j.getObjValAs? (List String) "sourceMembers").toOption.getD []
    return ⟨.ofList protect, .ofList workers, .ofList frames, .ofList rows, .ofList sourceMembers⟩

def writeNative (output : String) (product : NativeFiles) : IO PUnit := do
  IO.FS.writeFile output product.code
  IO.FS.writeFile (output ++ ".remarks") (toJson product.remarks).compress
  if let some header := product.header then IO.FS.writeFile (output ++ ".h") header

private structure EmitJob where
  input : String
  output : String
  position : Option Nat
  together : Option (List Nat)
  policy : Option RenderPolicy
  deriving FromJson

private structure EmitBatch where
  jobs : List EmitJob
  headers : List (String × String)
  signatures : Bool
  previous : Option String
  deriving FromJson

private abbrev SelectedPlan := String × Array Recipe

deriving instance ToJson for Native.TypeExtent

structure Emission where
  inlineOffsets : List (String × Nat)
  signatures : List (String × List String)
  typeExtents : List Native.TypeExtent
  deriving ToJson

def emit (input output : String) (headers : ProviderHeaders := {}) (signatures := false)
    (recent : Option Recipe := none) (policy : RenderPolicy := {}) : IO Emission := do
  let (product, offsets) ← match recent with
    | some r => IO.ofExcept (renderOne r.reopened headers policy)
    | none => do IO.ofExcept (renderRequest (← JsonInput.readFile input) headers policy)
  writeNative output product
  let types := if signatures then product.prototypes.map fun p => (p.symbol,p.types) else []
  return ⟨offsets,types,product.typeExtents⟩

private def emitTogether (job : EmitJob) (headers : ProviderHeaders)
    (positions : List Nat) (recent : Array Recipe) : IO Emission := do
  let policy := job.policy.getD {}
  let cached := if positions.isEmpty then none else positions.mapM (recent[·]?)
  let entries ← match cached with
    | some entries => pure entries
    | none => read (α := List Recipe) job.input
  let (r,others) ← IO.ofExcept (workerGroup entries policy)
  let r := if cached.isSome then r.reopened else r
  let product ← IO.ofExcept (renderWorkers r others headers policy)
  writeNative job.output product
  return ⟨[],[],[]⟩

structure AdmissionRequest extends SourceRequest where
  reuseBodies : Option Bool
  deriving FromJson

private def dataReads (image : Unit) : Json :=
  Json.mkObj <| image.members.filterMap fun m => do
    let b ← m.body
    let names := linkedByteNames b.decl
    if names.isEmpty then none else some (m.signature.name,toJson (Std.HashSet.ofList names).toList)

private structure ExpansionQueries where
  calls : Std.HashSet String := {}
  types : Std.HashSet String := {}
  templates : Std.HashSet String := {}

/-- A package template precedes a public file re-export. A visible
    procedure or constructor precedes an implicit fragment call.
    Expansion removes those choices from the checked declarations. -/
private def expansionQueries (r : SourceRequest) (files : Source.Files) : ExpansionQueries := Id.run do
  if r.imports.isEmpty then return {}
  let mut scopes : List (String × Source.LocalNames.Scope) := []
  for (file,f) in files.preparedFrames do
    if f.expansion.isSome && !f.headers.isEmpty then scopes := (file,f.localNames) :: scopes
  let some env := files.texts.findSome? (fun (file,_) => files.frameImports[file]?) | return {}
  let edges := (env.calls.fileScope.map (·.publicImports.get.edges)).getD {}
  if scopes.isEmpty && edges.isEmpty then return {}
  let exposed := edges.fold (init := ({} : Std.HashSet String)) fun paths _ deps => paths.insertMany deps
  let mut templates : Std.HashSet String := {}
  for file in exposed do
    templates := templates.insertMany (files.frameImports.getD file {}).ownInputs.keys
  let mut providers : Std.HashMap String (List String) := {}
  for (name,group) in env.published.candidates.get do
    for f in group do
      if exposed.contains f.file then templates := templates.insert name
      if !scopes.isEmpty && f.statements && !f.assembly then
        providers := providers.insert f.file (name :: providers.getD f.file [])
  let mut imported := []
  for (name,f) in r.templateImports.getD [] do
    templates := templates.erase name
    if f.statements && !f.assembly then imported := name :: imported
  if scopes.isEmpty || (providers.isEmpty && imported.isEmpty) then return {templates}
  -- Pool roots by open prefix, traversing each import diamond only once.
  let select := fun (prefixes : Source.LocalNames.Scope → List String) => Id.run do
    let mut roots : Std.HashMap String (List String) := {}
    for (file,s) in scopes do
      for stem in prefixes s do
        roots := roots.insert stem (file :: files.dependencies.getD file [] ++ roots.getD stem [])
    let mut names : Std.HashSet String := {}
    for (stem,paths) in roots do
      for name in imported do names := names.insert (stem ++ name)
      for file in Source.Reachable.visit edges {} paths do
        for name in providers.getD file [] do names := names.insert (stem ++ name)
    return names
  let exact := select fun _ => [""]
  return {calls := exact.union (select (·.targets.prefixes)), types := exact.union (select (·.types.prefixes)), templates}

/-- Name resolution observes both selected declarations and higher-priority
    spellings whose absence determined the selection. -/
private structure NameQueries where
  modules : List String
  calls : List String
  types : List String
  members : List (Ty × String)

private def Admitted.nameQueries (result : Admitted) (expanded : ExpansionQueries) : NameQueries := Id.run do
  let prepared := result.sources
  let mut calls := expanded.calls
  let mut types := expanded.types
  let mut members : Std.HashSet (Ty × String) := {}
  -- An explicit selection must resolve without a collision, even when unused.
  for a in prepared.localAliases do
    types := types.insert a.name
    match a.kind with
    | .nominal => types := types.insert a.target
    | .procedure => calls := (calls.insert a.name).insert a.target
  let mut moduleNames : Std.HashSet String := {}
  for info in prepared.infos do
    for (_,name) in info.aliases do moduleNames := moduleNames.insert name
  for m in result.modules do
    for d in m.declarations do
      if let "import" :: name :: _ := d.words then moduleNames := moduleNames.insert name
      for name in d.missingCalls?.getD [] do
        calls := calls.insert name
      for name in d.missingTypes?.getD [] do
        types := types.insert name
      for member in d.memberLookups?.getD [] do
        members := members.insert member
  return ⟨moduleNames.toList,calls.toList,types.toList,members.toList⟩

private def Admitted.metadata (result : Admitted) (request : AdmissionRequest) (expanded : ExpansionQueries) : Json :=
  let queries := result.nameQueries expanded
  let ⟨result,_,paths,prepared,_,localFiles⟩ := result
  let clients := clientSignatures result.image
  let ranges := entryRanges clients prepared.rules
  -- A typed implementation can rename its slots. Retain the public
  -- labels after expanding parameters, before positional normalization.
  let names := clients.filterMap fun (symbol,_) =>
    (prepared.signatures[symbol]?).map fun call => (symbol,toJson (call.frame.formals.map (·.name)))
  let extra := if (request.dataSymbols.getD []).isEmpty then [] else [("dataReads",dataReads result.image)]
  Json.mkObj <| extra ++ [("files",toJson paths),("localFiles",toJson localFiles),("logical",prepared.logical),("templates",toJson prepared.templates),
    ("moduleNames",toJson queries.modules),("memberLookups",toJson queries.members),("interfaceTypes",toJson (interfaceTypes result.image)),
    ("missingTemplates",toJson expanded.templates.toList),
    ("logicalUses",toJson prepared.uses),("missingCalls",toJson queries.calls),("missingTypes",toJson queries.types),("entryRanges",ranges),
    ("entryNames",Json.mkObj names),("clientSignatures",Json.mkObj clients),("memoRecords",toJson result.recordTerms)]

def admitRequest (input output : String) (openTables? : Option OpenTables := none) : IO Json := do
  let request : AdmissionRequest ← read input
  let r := request.toSourceRequest
  let deps ← r.imports.mapM (fun f => read (α := Unit) f)
  let old ← MemoFile.load r.previous
  let loaded ← loadSources r deps none
  let expanded := expansionQueries r loaded.files
  let admitted ← loaded.admit r deps old.previous.toList openTables?
  let data ← MemoFile.publish output admitted.product old.encoded (request.reuseBodies.getD false)
  return data.mergeObj (admitted.metadata request expanded)

private def planRequest (input output : String) : IO SelectedPlan := do
  let r : LinkRequest ← read input
  let units ← r.packages.mapM (fun f => read (α := Unit) f)
  let result ← IO.ofExcept (r.compile units)
  let selected := (input, result.units.toArray)
  let data ← publishPlan output result
  IO.FS.writeFile output data.compress
  return selected

private def run (mode input output : String) (previous : Option SelectedPlan := none) : IO PUnit := do
  let data ← match mode with
    | "admit" => admitRequest input output
    | "inspect-edits" => do
      let request : EditRequest ← read input
      let edits ← read (α := Array Inspect.Replacement) request.edits
      let deps ← request.imports.mapM (fun f => read (α := Unit) f)
      inspectReplacements request.toSourceRequest deps edits request.allowLocalRenaming request.explain
    | "contract" => do
      let j ← JsonInput.readFile input
      let image ← IO.ofExcept (j.getObjValAs? Unit "image")
      let logical ← IO.ofExcept (j.getObjVal? "logical")
      let entry ← IO.ofExcept (j.getObjValAs? (Option String) "entry")
      IO.ofExcept (Promises.describe image logical (entry.map (fun n => [n])))
    | "edit-positions" => do
      let modules : List Json ← read input
      let mut scope : Surface.Package.Scope := {}
      for m in modules do scope := scope.add (← IO.ofExcept (Surface.Package.Interface.fromApi m)) false
      let prepared ← IO.ofExcept (Surface.Package.prepare ⟨scope,#[],#[],#[],{}⟩ none)
      pure (toJson (editPositions prepared).toList)
    | "signature" => do
      let r : SignatureRequest ← read input
      IO.ofExcept r.report
    | "refresh" => do
      let paths : List String ← read input
      let source :: imports := paths | throw (IO.userError "missing package for summary refresh")
      let units ← imports.mapM (fun f => read (α := Unit) f)
      pure <| toJson (← IO.ofExcept (refresh (← read source) units))
    | "declarations" => do
      let paths : List String ← read input
      let units ← paths.mapM (fun f => read (α := Unit) f)
      IO.FS.writeFile output (Vive.JsonOutput.encode (← IO.ofExcept (declarations units))).compress
      return
    | "run" => do
      let r : RunRequest ← read input
      let units ← r.packages.mapM (fun f => read (α := Unit) f)
      let bytes ← readByteFiles r.byteFiles
      IO.ofExcept (invokeReference units r.root r.inputs r.entryRanges (bytes := bytes))
    | "data-reads" => do
      let r : DataRequest ← read input
      let units ← r.packages.mapM (fun f => read (α := Unit) f)
      pure <| toJson (← IO.ofExcept (byteInitializerReads units r.root))
    | "data" => do
      let r : DataRequest ← read input
      let units ← r.packages.mapM (fun f => read (α := Unit) f)
      let bytes ← readByteFiles r.byteFiles
      let data ← IO.ofExcept (evaluateBytes units r.root r.size (100000 * max 1 r.size) bytes)
      return ← IO.FS.writeBinFile output data
    | "inspect" => do
      let r : RunRequest ← read input
      let units ← r.packages.mapM (fun f => read (α := Unit) f)
      let checked ← IO.ofExcept (link units)
      IO.ofExcept (Opt.report checked {root := r.root, stage := "input", emit := "ssa", json := true})
    | "plan" => return ← discard (planRequest input output)
    | "loops" => do
      let paths : List String ← read input
      let profiles ← paths.mapM fun path => do
        let recipe : Recipe ← read path
        let (graph,l) ← IO.ofExcept recipe.prepare
        let workers := l.planWorkers ((recipe.tables graph).words l.graph) (fun _ => none)
        pure (recipe.symbol,JsonOutput.encode (LoopReport.packageProfiles workers))
      return ← IO.FS.writeFile output (JsonOutput.object profiles).compress
    | "emit" => return ← discard (emit input output)
    | "emit-many" => do
      let r : EmitBatch ← read input
      let headers := Std.HashMap.ofList r.headers
      let recipes := match previous with
        | some (path,rs) => if r.previous == some path then rs else #[]
        | none => #[]
      let jobs ← r.jobs.mapM fun job => do
        if let some positions := job.together then
          return ← IO.asTask (emitTogether job headers positions recipes)
        let recent := job.position.bind (recipes[·]?)
        IO.asTask (emit job.input job.output headers r.signatures recent (job.policy.getD {}))
      let emitted ← (jobs.map Task.get).mapM IO.ofExcept
      return ← IO.FS.writeFile output (toJson emitted).compress
    | _ => throw (IO.userError s!"unknown package compiler operation '{mode}'")
  IO.FS.writeFile output data.compress
  return

/-- A completed plan may supply recipes to the very next operation.
    Nonmatching requests and fresh processes use the published files. -/
private def serve : IO PUnit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut selected := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let previous := selected
    selected := none
    let reply ← try
      let args : List String ← IO.ofExcept ((JsonInput.parse line).bind fromJson?)
      let [mode,src,dst] := args | throw (IO.userError "expected operation, input and output")
      if mode == "admit-tables" then
        let supply : OpenTables := fun names => do
          output.putStrLn (toJson names).compress
          output.flush
          IO.ofExcept ((JsonInput.parse (← input.getLine)).bind fromJson?)
        IO.FS.writeFile dst (← admitRequest src dst (some supply)).compress
      else if mode == "plan" then
        selected := some (← planRequest src dst)
      else run mode src dst previous
      pure Json.null
    catch e => pure (Json.str (toString e))
    output.putStrLn reply.compress
    output.flush

def command (args : List String) : IO UInt32 := do
  try
    match args with
    | ["serve"] => serve
    | [mode,input,output] => run mode input output
    | _ =>
      IO.eprintln "packageCore serve | admit|signature|contract|refresh|declarations|run|data-reads|data|inspect|inspect-edits|plan|loops|emit|emit-many REQUEST OUTPUT"
      return (2 : UInt32)
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Package
