-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Load
import Vive.Compiler.Package.MemoFile
import Vive.Compiler.Package.Reference
import Vive.JsonInput
import Vive.Surface.Package.Signature

namespace Vive.Compiler.Package
open Lean Core

/-- Logical APIs are read from the normally admitted root package header. -/
structure SignatureRequest where
  identity : String
  logical : Json
  entry : Option String := none
  deriving FromJson

structure RunRequest where
  packages : List String
  root : String
  inputs : List String
  entryRanges : List WordContract := []
  deriving FromJson

private def read [FromJson α] (file : String) : IO α := do
  IO.ofExcept (fromJson? (← JsonInput.readFile file))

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

def renderRecipes (input : Json) (headers : ProviderHeaders) (protect : Std.HashSet String := {}) :
    Result (NativeFiles × List (String × Nat)) := do
  match input with
  | .arr _ => renderStateWithSplits (← fromJson? input) headers protect
  | _ =>
    let recipe : Recipe ← fromJson? input
    let p ← render recipe headers (protect.contains recipe.symbol)
    let split := p.inline?.bind fun h => p.host?.map fun w => (h.symbol,w.publicHeader.utf8ByteSize)
    return (p.files,split.toList)

/-- A recipe with its own symbol takes precedence over request metadata. -/
def renderRequest (request : Json) (headers : ProviderHeaders := {}) : Result (NativeFiles × List (String × Nat)) :=
  match request.getObjVal? "symbol", request.getObjVal? "recipe" with
  | .error _, .ok input => do
    let symbols ← request.getObjValAs? (List String) "protect"
    renderRecipes input headers (.ofList symbols)
  | _, _ => renderRecipes request headers

def writeNative (output : String) (product : NativeFiles) : IO PUnit := do
  IO.FS.writeFile output product.code
  IO.FS.writeFile (output ++ ".remarks") (toJson product.remarks).compress
  if let some header := product.header then IO.FS.writeFile (output ++ ".h") header

def emit (input output : String) (headers : ProviderHeaders := {}) : IO (List (String × Nat)) := do
  let request ← JsonInput.readFile input
  let (product, offsets) ← IO.ofExcept (renderRequest request headers)
  writeNative output product
  return offsets

structure AdmissionRequest extends SourceRequest where
  reuseBodies : Option Bool
  deriving FromJson

def Admitted.metadata (result : Admitted) : Json := Id.run do
  let ⟨result,modules,paths,prepared,_⟩ := result
  let clients := clientSignatures result.image
  let ranges := entryRanges clients prepared.rules
  -- A typed implementation can rename its slots. Retain the public
  -- labels after expanding parameters, before positional normalization.
  let names := clients.filterMap fun (symbol,_) =>
    (prepared.signatures[symbol]?).map fun call => (symbol,toJson (call.frame.formals.map (·.name)))
  let mut missingCalls : Std.HashSet String := {}
  let mut moduleNames : Std.HashSet String := {}
  for info in prepared.infos do
    for (_,name) in info.aliases do moduleNames := moduleNames.insert name
  for m in modules do
    for d in m.declarations do
      if let "import" :: name :: _ := d.words then moduleNames := moduleNames.insert name
      for name in d.missingCalls?.getD [] do
        missingCalls := missingCalls.insert name
  return Json.mkObj [("files",toJson paths),("logical",prepared.logical),("templates",toJson prepared.templates),
    ("moduleNames",toJson moduleNames.toList),("interfaceTypes",toJson (interfaceTypes result.image)),
    ("logicalUses",toJson prepared.uses),("missingCalls",toJson missingCalls.toList),("entryRanges",ranges),
    ("entryNames",Json.mkObj names),("clientSignatures",Json.mkObj clients)]

def admitRequest (input output : String) : IO Json := do
  let request : AdmissionRequest ← read input
  let r := request.toSourceRequest
  let deps ← r.imports.mapM (fun f => read (α := Unit) f)
  let old ← MemoFile.load r.previous
  let admitted ← admitSources r deps old.previous.toList
  let data ← MemoFile.publish output admitted.product old.encoded (request.reuseBodies.getD false)
  return data.mergeObj admitted.metadata

def Recipe.summary (r : Recipe) : Json := Id.run do
  let mut calls : Std.HashSet String := {}
  let mut fpCalls : Std.HashSet String := {}
  for bodies in [r.bodies,r.inlineBodies] do
    for body in bodies do
      if let some (.linked w) := body.decl.nativeLeaf then
        calls := calls.insert w.symbol
        if Native.inheritedControls w.toLinkedWorker then fpCalls := fpCalls.insert w.symbol
  -- Both the compiled and inline layouts can select providers from this inventory.
  let storage := (r.records.filter StorageProvider.has).map Record.origin
  return Json.mkObj [
    ("symbol",toJson r.symbol), ("root",toJson r.roots.head!.1), ("host",toJson r.host),
    ("runtime",toJson r.runtime), ("imports",toJson r.imports), ("states",toJson r.stateTypes),
    ("foreign",toJson (providerOrigins r.bodies storage)), ("inlineForeign",toJson (providerOrigins r.inlineBodies)),
    ("strict",toJson (r.flags.testBit 1)), ("fpWorker",toJson (!r.host && !r.flags.testBit 1 && r.flags.testBit 4)),
    ("fpCalls",toJson fpCalls.toList.mergeSort), ("calls",toJson calls.toList.mergeSort)]

/-- Only linkage and cache decisions cross into the build driver. Keep
    each recipe encoded until Core consumes it, even on a partial replan. -/
def publishPlan (output : String) (plan : LinkPlan) : IO Json := do
  let units ← IO.FS.withFile (output ++ ".recipes") .write fun h => do
    let mut units := #[]
    for r in plan.units do
      h.putStrLn (toJson r).compress
      units := units.push r.summary
    return units
  return (toJson {plan with units := []}).setObjVal! "units" (.arr units)

private def run (mode input output : String) : IO PUnit := do
  let data ← match mode with
    | "admit" => admitRequest input output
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
      let r : SignatureRequest <- read input
      IO.ofExcept (Surface.Package.callableSignatures r.identity r.logical r.entry)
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
      IO.ofExcept (invokeReference units r.root r.inputs r.entryRanges)
    | "inspect" => do
      let r : RunRequest ← read input
      let units ← r.packages.mapM (fun f => read (α := Unit) f)
      let checked ← IO.ofExcept (link units)
      IO.ofExcept (Opt.report checked {root := r.root, stage := "input", emit := "ssa", json := true})
    | "plan" => do
      let r : LinkRequest ← read input
      let units ← r.packages.mapM (fun f => read (α := Unit) f)
      let result ← IO.ofExcept (r.compile units)
      publishPlan output result
    | "loops" => do
      let paths : List String ← read input
      let profiles ← paths.mapM fun path => do
        let recipe : Recipe ← read path
        let (_,l) ← IO.ofExcept recipe.prepare
        let workers := l.planWorkers (PreparedTables.empty.words l.graph) (fun _ => none)
        pure (recipe.symbol,JsonOutput.encode (LoopReport.packageProfiles workers))
      return ← IO.FS.writeFile output (JsonOutput.object profiles).compress
    | "emit" => return ← discard (emit input output)
    | "emit-many" => do
      let (paths,bindings) ← read (α := List (String × String) × List (String × String)) input
      let headers := Std.HashMap.ofList bindings
      let jobs ← paths.mapM fun (src,dst) => IO.asTask (emit src dst headers)
      let offsets ← (jobs.map Task.get).mapM IO.ofExcept
      return ← IO.FS.writeFile output (toJson offsets.flatten).compress
    | _ => throw (IO.userError s!"unknown package compiler operation '{mode}'")
  IO.FS.writeFile output data.compress
  return

/-- A build may submit successive operations to the same compiler process.
    Each request still opens its own inputs and publishes its own output. -/
private def serve : IO PUnit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let reply ← try
      let args : List String ← IO.ofExcept ((JsonInput.parse line).bind fromJson?)
      let [mode,src,dst] := args | throw (IO.userError "expected operation, input and output")
      run mode src dst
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
      IO.eprintln "packageCore serve | admit|signature|contract|refresh|declarations|run|inspect|plan|loops|emit|emit-many REQUEST OUTPUT"
      return (2 : UInt32)
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Package
