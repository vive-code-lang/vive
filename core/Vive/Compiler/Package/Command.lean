-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Link
import Vive.Compiler.Package.Together
import Vive.Compiler.Package.Replacements
import Vive.Compiler.Package.MemoFile
import Vive.Compiler.Package.Reference
import Vive.Compiler.LoopReport.Profiles
import Vive.Compiler.Opt.Input
import Vive.Core.Declarations.Encoding
import Vive.Core.Declarations.Checked
import Vive.JsonInput
import Vive.Compiler.Package.Signature
import Vive.Compiler.Package.Discovery
import Vive.Compiler.Package.SourceContract
import Vive.JsonOutput

namespace Vive.Compiler.Package
open scoped TreeCodec
open Lean Core

def declarations (units : List Unit) : Result Declarations.Interface := do
  let checked ← link units
  let rows := Member.requirementsByName (units.flatMap (·.members))
  return Declarations.ofChecked checked rows

structure EditRequest extends SourceRequest where
  edits : String
  allowLocalRenaming : Bool := false
  explain : Bool := false
  deriving FromJson

structure RunRequest where
  packages : List String
  root : String
  inputs : List String
  bodySelectors : Option BodySelectors := none
  nominals : Option (List (String × String)) := none
  byteFiles : Option (List (String × String)) := none
  deriving FromJson

def RunRequest.reply (bytes : BytePayloads) (r : RunRequest) (units : List Unit) : Result Json :=
  let label := fun key => (Source.preferredNames (Std.HashMap.ofList (r.nominals.getD [])))[key]?
  invokeReference units r.root r.inputs (bytes := bytes) (names := label) (selectors := r.bodySelectors.getD [])

structure DataRequest where
  packages : List String
  root : String
  size : Nat
  byteFiles : Option (List (String × String)) := none
  deriving FromJson

private def read [FromJson α] (file : String) : IO α := do
  IO.ofExcept (fromJson? (← JsonInput.readFile file))

def decodeImage [FromJson α] (json : Json) : IO α :=
  IO.ofExcept (decodeImage? json)

def readImage (file : String) : IO Unit := do
  decodeImage (← JsonInput.readFile file)

private abbrev Parsed (text : String) :=
  {image : Except String Unit // image = (JsonInput.parse text).bind decodeImage?}

private abbrev OpenImports := Std.HashMap String (Σ text, Parsed text)

/-- Adjacent admissions often read the same generic provider. Read the
    file on every request. Even a reused image denotes this exact text. -/
private def readImport (previous : OpenImports) (current : IO.Ref OpenImports)
    (file : String) : IO Unit := do
  let text ← IO.FS.readFile file
  let parsed : Parsed text := Id.run do
    if let some ⟨old,image⟩ := previous[file]? then
      if same : old = text then return same ▸ image
    return ⟨(JsonInput.parse text).bind decodeImage?,rfl⟩
  let image ← IO.ofExcept parsed.val
  current.modify (·.insert file ⟨text,parsed⟩)
  return image

def readByteFiles (files : Option (List (String × String))) : IO BytePayloads := do
  let mut bytes : BytePayloads := {}
  for (name,path) in files.getD [] do
    bytes := bytes.insert name (← IO.FS.readBinFile path).data
  return bytes

/-- An importer of an opaque worker needs the nominals in its frame. It does
    not need the local places or callees of the already checked body. -/
private def typeNames := Ty.foldTerms fun (names : Std.HashSet String) ty => match ty with
  | .named n _ | .host (.record n) | .host (.slice (.record n)) => names.insert n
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
  let reopen := List.map Normalized.body
  {r with bodies := reopen r.bodies, inlineBodies := reopen r.inlineBodies,
          initializers? := r.initializers?.map fun c => {c with bodies := reopen c.bodies}}

/-- Placement belongs to the final link. The same policy applies whether
    the recipe comes from a recent plan or from disk. -/
private instance : FromJson RenderPolicy where
  fromJson? j := do
    let protect ← j.getObjValAs? (List String) "protect"
    let entries ← j.getObjValAs? (List (String × List String)) "inlineWorkers"
    let frames ← j.getObjValAs? (List (String × List Nat)) "frames"
    let rows ← j.getObjValAs? (List (String × (String × Bool))) "rows"
    let sourceMembers := (j.getObjValAs? (List String) "sourceMembers").toOption.getD []
    let masked := (j.getObjValAs? (List String) "masked").toOption.getD []
    let aliases ← j.getObjValAs? (List (String × List String)) "productAliases"
    let headers ← j.getObjValAs? (List (String × List (String × List String))) "providerAliases"
    return { protect := .ofList protect, frames := .ofList frames,
             inlineWorkers := Analysis.toMap entries fun (name,selected) => (name,.ofList selected),
             rows := .ofList rows, sourceMembers := .ofList sourceMembers, masked := .ofList masked,
             productAliases := .ofList aliases,
             providerAliases := Analysis.toMap headers fun (path,names) => (path,.ofList names) }

private def writeDocument (output : String) (data : Json) :=
  IO.FS.writeFile output (JsonOutput.document data)

def writeNative (output : String) (product : NativeFiles) : IO PUnit := do
  IO.FS.writeFile output product.code
  writeDocument (output ++ ".remarks") (toJson product.remarks)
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

instance : ToJson Native.TypeExtent where
  toJson e := .arr #[.str e.name, toJson e.start, toJson e.stop, toJson e.aliasOf]

structure Emission where
  inlineOffsets : List (String × Nat)
  signatures : List (String × List String)
  results : List (String × List (String × String))
  objects : List (String × List (String × Json))
  typeExtents : List Native.TypeExtent
  foreignFunctions? : Option ForeignFunctions
  deriving ToJson

private def NativeFiles.foreignFunctions? (p : NativeFiles) :=
  if p.foreignFunctions.isEmpty then none else some p.foreignFunctions

def emit (input output : String) (headers : ProviderHeaders := {}) (signatures := false)
    (recent : Option Recipe := none) (policy : RenderPolicy := {}) : IO Emission := do
  let (product, offsets) ← match recent with
    | some r => IO.ofExcept (renderOne r.reopened headers policy)
    | none => do IO.ofExcept (renderRequest (← JsonInput.readFile input) headers policy)
  writeNative output product
  let api := if signatures then product.prototypes else []
  let types := api.map fun p => (p.symbol,p.types)
  let results := api.filterMap fun p => if p.resultFields.isEmpty then none else some (p.result,p.resultFields)
  return ⟨offsets,types,results,api.flatMap (·.layouts Json.str toJson),product.typeExtents,product.foreignFunctions?⟩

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
  return ⟨[],[],[],[],[],product.foreignFunctions?⟩

structure AdmissionRequest extends SourceRequest where
  reuseBodies : Option Bool
  deriving FromJson

private def dataReads (image : Unit) : Json :=
  Json.mkObj <| image.members.filterMap fun m => do
    let b ← m.body
    let names := linkedByteNames b.decl
    if names.isEmpty then none else some (m.signature.name,toJson (Std.HashSet.ofList names).toList)

def Admitted.metadata (admitted : Admitted) (request : AdmissionRequest) : Json :=
  let result := admitted.product
  let prepared := admitted.sources
  -- Only shared declarations can rename the public formals in their body.
  let clients := if prepared.signatures.isEmpty then [] else
    result.image.members.filterMap fun m => do
      let name := m.signature.name
      let call ← prepared.signatures[name]?
      let header := toJson (clientSignature m.signature)
      return (name,header.setObjVal! "logicalCall" (Promises.sourceShape call.frame))
  let extra := if (request.dataSymbols.getD []).isEmpty then [] else [("dataReads",dataReads result.image)]
  Json.mkObj <| extra ++ [("files",toJson admitted.paths),("localFiles",toJson admitted.localFiles),("logical",prepared.logical),
    ("templates",toJson prepared.templates),("templateBindings",toJson admitted.templateBindings),
    ("interfaceTypes",toJson (interfaceTypes result.image)),
    ("selectorTypes",toJson admitted.selectors.1),
    ("logicalUses",toJson (admitted.selectors.2 ++ prepared.uses)),
    ("clientSignatures",Json.mkObj clients),("memoRecords",toJson result.recordTerms)]

def admitRequest (input output : String) (openTables? : Option OpenTables := none)
    (image : String → IO Unit := readImage) : IO Json := do
  let request : AdmissionRequest ← read input
  let r := request.toSourceRequest
  let deps ← r.imports.mapM image
  let old ← MemoFile.load r.previous
  let admitted ← admitSources r deps old.previous.toList (openTables? := openTables?)
  let data ← MemoFile.publish output admitted.product old.encoded (request.reuseBodies.getD false)
  return data.mergeObj (admitted.metadata request)

private def planRequest (input output : String) : IO SelectedPlan := do
  let r : LinkRequest ← read input
  let units ← r.packages.mapM readImage
  let result ← IO.ofExcept (r.compileSources units)
  let selected := (input, result.units.toArray)
  let data ← publishPlan output result
  writeDocument output data
  return selected

/-- The first diagnostic for a propagated fact does not identify every
    body that needs it. Read each checked body before propagation, keeping
    the live residents of a call conditional on the selected callee. -/
private def cleanupFacts (units : List Unit) : Result Json := do
  let program <- link units
  let localOnly : CallRestrictions := {blocked := {}}
  let ctx := Requirements.Context.ofProgram program localOnly none
  let sources ← CallPolicy.sources .noFault program
  let risky := sources.blocked
  let mut calls := #[]
  let mut properties := #[]
  let mut limits := #[]
  let mut checks := #[]
  let mut held := #[]
  for q in program.procs do
    let name := q.decl.name
    -- Package dependencies also include implicit storage hooks. Only
    -- executable calls (including callbacks) propagate fault status.
    if risky.contains name then calls := calls.push (name,(← q.callSites).length)
    if q.decl.params.isEmpty then continue
    let sites ← q.filterMapReachable (Requirements.select ctx.procs localOnly)
    let uses := Requirements.initialUses ctx q ++ (← Parallel.requirements program q) ++
      sites.flatMap (fun s => s.uses q program ctx.method?) ++ (← Requirements.objectUses ctx q sites)
    let mut bounds := #[]
    let mut integers := #[]
    let mut residual := #[]
    for u in uses do
      match u.goal with
      | .property k ty =>
        let some params := k.parameters program.records ty | throw (k.refusal ty)
        for param in params do bounds := bounds.push (k,param)
      | .integerLimit (.var param) limit => integers := integers.push (limit,param)
      | .bytePlain ty => residual := residual.push (u.goal,[ty])
      | .sharedBank app _ | .isolated app | .workerSafe app | .restricted app _ =>
        residual := residual.push (u.goal,app.types)
      | .integerLimit .. | .binding .. | .disposeOnFault .. => pure ()
    if !bounds.isEmpty then properties := properties.push (name,bounds.toList.eraseDups)
    if !integers.isEmpty then limits := limits.push (name,integers.toList.eraseDups)
    if !residual.isEmpty then
      let tests := residual.toList.eraseDups.map fun (g,types) =>
        (g,q.decl.params.filter fun n => types.any fun (t : Ty) => t.anyTerm (· == Ty.var n))
      checks := checks.push (name,tests)
    -- Site order is the order of the published reachable call operands.
    let mut index := 0
    for s in sites do
      let .step (.call target _ args _) .. := s.instruction | continue
      if risky.contains target then
        let residents := (s.held q args).flatMap (Requirements.guardedResidents program.records)
        if !residents.isEmpty then
          held := held.push (Json.arr #[toJson name,toJson index,toJson residents.eraseDups])
      index := index + 1
  return Json.mkObj [("properties",toJson properties),("limits",toJson limits),
    ("checks",toJson checks),("faults",toJson sources.direct),("risky",toJson calls),("held",toJson held)]

private def cleanupLimit :=
  "open family cleanup search exceeded its type budget; supply a concrete receiver or review the implementation separately"

/-- Count the expanded type before hashing or specializing it. Repeated
    subterms can share a value without sharing their traversal cost. -/
private def chargeType : Nat → Nat → Ty → Result Nat
  | 0, _, _ | _, 0, _ => throw cleanupLimit
  | d+1, n+1, .named _ args => args.foldlM (chargeType d) n
  | d+1, n+1, t => match t.inner? with
    | some child => chargeType d n child
    | none => pure n

private def chargeCall (left : Nat) (app : ProcInstance) : Result Nat := do
  let n+1 := left | throw cleanupLimit
  app.types.foldlM (chargeType 128) n

/-- A single choice can fix a tuple with factorially many reachable
    permutations. Spend the remainder of the same search budget before
    queuing each edge. Missing implementations invalidate their callers,
    not other roots sharing the batch. -/
private def cleanupClosure (p : Checked) (roots : List ProcInstance) (budget : Nat) :
    Result (List ProcInstance × Std.HashMap ProcInstance ProcInstance) := do
  let procs := p.proceduresByName
  let methods := p.methodReader roots.length
  let mut pending : List (Option ProcInstance × ProcInstance) := []
  let mut remaining := budget
  for root in roots do
    remaining ← chargeCall remaining root
    pending := (none,root) :: pending
  let mut targets : Std.HashMap ProcInstance ProcInstance := {}
  let mut seen : Std.HashSet ProcInstance := {}
  let mut instances := []
  let mut edges := []
  let mut missing := []
  for _ in [:budget] do
    let (parent,call) :: rest := pending | break
    pending := rest
    let .ok worker := methods.selectMethod call | do
      if let some caller := parent then missing := caller :: missing
      continue
    if let some caller := parent then edges := (caller,worker) :: edges
    else targets := targets.insert call worker
    if seen.contains worker then continue
    seen := seen.insert worker
    instances := worker :: instances
    let some q := procs[worker.name]? | throw s!"unknown procedure '{worker.name}'"
    let bindings := q.decl.params.zip worker.types
    unless worker.types.isEmpty do
      -- Preparing a generic instance copies its frame and redirects
      -- the instruction sites. Charge that work before building aliases.
      if remaining < q.code.size then throw cleanupLimit
      remaining := remaining - q.code.size
      for slot in q.decl.slots do
        remaining ← chargeType 128 remaining (slot.ty.subst bindings)
    for (name,types) in ← q.callSites do
      let child := ProcInstance.ofCall name types bindings
      remaining ← chargeCall remaining child
      pending := (some worker,child) :: pending
  let failed := Dependents.members edges missing
  return (instances.filter (!failed.contains ·), targets.filter fun _ target => !failed.contains target)

/-- An exact binding consumes its dispatch keys. A generic worker may
    keep a key in a slot, including in a callee. Use admission's actual
    frame projection and requirement reducer for both cases. -/
private def cleanupFrames (p : Checked) (roots : List ProcInstance) (budget : Nat) :
    Result (Requirements.Context × Std.HashMap ProcInstance ProcInstance) := do
  let (instances,targets) ← cleanupClosure p roots budget
  let (safety,visits,_) ← AdmissionInstances.prepare p instances (p.procs.map (·.decl))
  let frames := Std.HashMap.ofList (instances.zip visits)
  let ctx ← Requirements.Context.forInference safety visits []
  return (ctx, targets.map fun _ target => frames[target]!)

/-- Only a complete substitution fixes padding, bank forwarding or a
    worker's effect. Resolve those obligations together on the checked graph. -/
private def cleanupChecks (units : List Unit) (budget : Nat)
    (requests : List (Requirements.Predicate × List (String × Ty))) : Result Json := do
  let p ← link units
  let goals := requests.map fun (g,bs) => g.subst bs
  let roots := goals.filterMap fun
    | .isolated app | .workerSafe app | .restricted app _ | .sharedBank app _ => some app
    | _ => none
  let frames := Thunk.mk fun _ => cleanupFrames p roots budget
  let results ← goals.mapM fun goal => do
    match goal with
    | .bytePlain t => return (ObjectShape.opening p.records (.view false t) .bytes).isOk
    | .isolated app | .workerSafe app | .restricted app _ | .sharedBank app _ =>
      let (ctx,targets) ← frames.get
      let some frame := targets[app]? | return false
      let use := Requirements.Use.direct (goal.map id (fun _ => frame)) "" "cleanup"
      return (Requirements.reduce ctx frame.name use matches .ok [])
    | _ => throw "unexpected cleanup condition"
  return toJson results

private def run (mode input output : String) (previous : Option SelectedPlan := none) : IO PUnit := do
  let data ← match mode with
    | "admit" => admitRequest input output
    | "discover" => do
      let request : Discovery.Request ← read input
      pure request.report
    | "source-contract" => do
      let r : SourceRequest ← read input
      let loaded ← loadSources r [] none (retainReaderTypes := true)
      let admitted ← loaded.admit r [] [] (retainWorkers := true)
      IO.ofExcept (SourceContract.describe admitted loaded.files)
    | "inspect-edits" => do
      let request : EditRequest ← read input
      let edits ← read (α := Array Inspect.Replacement) request.edits
      let deps ← request.imports.mapM readImage
      inspectReplacements request.toSourceRequest deps edits request.allowLocalRenaming request.explain
    | "contract" => do
      let r : ContractRequest ← decodeImage (← JsonInput.readFile input)
      IO.ofExcept r.report
    | "signature" => do
      let r : SignatureRequest ← decodeImage (← JsonInput.readFile input)
      IO.ofExcept (if r.entry.any (·.contains '#') then r.localReport else r.report)
    | "refresh" => do
      let paths : List String ← read input
      let source :: imports := paths | throw (IO.userError "missing package for summary refresh")
      let units ← imports.mapM readImage
      pure <| toJson (← IO.ofExcept (refresh (← readImage source) units))
    | "cleanup" => do
      let paths : List String ← read input
      IO.ofExcept (cleanupFacts (← paths.mapM readImage))
    | "cleanup-checks" => do
      let (paths,budget,goals) ← read input
      IO.ofExcept (cleanupChecks (← (paths : List String).mapM readImage) budget goals)
    | "declarations" => do
      let paths : List String ← read input
      let units ← paths.mapM readImage
      IO.FS.writeFile output (Vive.JsonOutput.encode (← IO.ofExcept (declarations units))).compress
      return
    | "run" => do
      let r : RunRequest ← read input
      let units ← r.packages.mapM readImage
      let bytes ← readByteFiles r.byteFiles
      IO.ofExcept (r.reply bytes units)
    | "data-reads" => do
      let r : DataRequest ← read input
      let units ← r.packages.mapM readImage
      pure <| toJson (← IO.ofExcept (byteInitializerReads units r.root))
    | "data" => do
      let r : DataRequest ← read input
      let units ← r.packages.mapM readImage
      let bytes ← readByteFiles r.byteFiles
      let data ← IO.ofExcept (evaluateBytes units r.root r.size (100000 * max 1 r.size) bytes)
      return ← IO.FS.writeBinFile output data
    | "inspect" => do
      let r : RunRequest ← read input
      let units ← r.packages.mapM readImage
      let checked ← IO.ofExcept (link units)
      let selected ← IO.ofExcept ({program := checked, name := r.root} : Opt.Root).select
      pure (toJson (← IO.ofExcept selected.input))
    | "plan" => return ← discard (planRequest input output)
    | "loops" => do
      let paths : List String ← read input
      let profiles ← paths.mapM fun path => do
        let recipe : Recipe ← read path
        let (graph,l) ← IO.ofExcept recipe.prepare
        let workers := l.planWorkers ((recipe.tables graph).read l.graph)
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
      return ← writeDocument output (toJson emitted)
    | _ => throw (IO.userError s!"unknown package compiler operation '{mode}'")
  writeDocument output data
  return

/-- A completed plan may supply recipes to the very next operation.
    Nonmatching requests and fresh processes use the published files. -/
private def serve : IO PUnit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut selected := none
  let imports ← IO.mkRef ({} : OpenImports)
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let previous := selected
    let recent ← imports.swap {}
    selected := none
    let reply ← try
      let args : List String ← IO.ofExcept ((JsonInput.parse line).bind fromJson?)
      let [mode,src,dst] := args | throw (IO.userError "expected operation, input and output")
      if mode == "admit-tables" then
        let supply : OpenTables := fun names => do
          output.putStrLn (JsonOutput.document (toJson names))
          output.flush
          IO.ofExcept ((JsonInput.parse (← input.getLine)).bind fromJson?)
        writeDocument dst (← admitRequest src dst (some supply) (readImport recent imports))
      else if mode == "plan" then
        selected := some (← planRequest src dst)
      else run mode src dst previous
      pure Json.null
    catch e => pure (Json.str (toString e))
    output.putStrLn (JsonOutput.document reply)
    output.flush

def command (args : List String) : IO UInt32 := do
  try
    match args with
    | ["serve"] => serve
    | [mode,input,output] => run mode input output
    | _ =>
      IO.eprintln "packageCore serve | admit|discover|signature|contract|source-contract|refresh|cleanup|cleanup-checks|declarations|run|data-reads|data|inspect|inspect-edits|plan|loops|emit|emit-many REQUEST OUTPUT"
      return (2 : UInt32)
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Package
