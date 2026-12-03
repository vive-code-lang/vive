-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Load
import Vive.Compiler.Opt.ProbeABI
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

private def emit (input output : String) : IO (Option (String × Nat)) := do
  let request ← JsonInput.readFile input
  let (product, boundary) ← IO.ofExcept <| match request with
    | .arr _ => (fromJson? request >>= renderState).map fun files => (files,none)
    | _ => (fromJson? request >>= render).map fun p =>
      let split := p.inline?.bind fun h => p.host?.map fun w => (h.symbol,w.publicHeader.utf8ByteSize)
      (p.files,split)
  IO.FS.writeFile output product.code
  IO.FS.writeFile (output ++ ".remarks") (toJson product.remarks).compress
  if let some header := product.header then IO.FS.writeFile (output ++ ".h") header
  return boundary

private structure AdmissionRequest extends SourceRequest where
  reuseBodies : Option Bool
  deriving FromJson

/-- Two JSON lines per procedure. Only the name, frame and source metadata
    need decoding. The next line holds the complete admission key. -/
private abbrev MemoHeader := String × SavedFrame × Option Json

/-- The persistent driver already holds the body from each matching row.
    Ordinary admission always returns a self-contained image. -/
private def publishAdmission (output : String) (result : Product)
    (encoded : Std.HashMap String (String × Option Json)) (incremental : Bool) : IO Json := do
  let hits := Std.HashSet.ofList result.reused
  let report := result.toAdmissionReport
  let cache := result.cache
  IO.FS.withFile (output ++ ".memo") .write fun h => do
    let mut members := #[]
    let mut cached := #[]
    for (name,prev) in cache, m in report.image.members do
      let details := if incremental then m.body.bind Body.details? else none
      let old := if hits.contains name then encoded[name]? else none
      let same := old.filter (·.2 == details)
      h.putStrLn <| match same with
        | some (line,_) => line
        | none => (toJson ((name,prev.toSavedFrame,details) : MemoHeader)).compress
      h.putStrLn prev.key.encode
      if same.isSome && details.isSome then
        cached := cached.push name
        members := members.push {m with body := none}
      else
        members := members.push m
    let data := toJson {report with image := {report.image with members := members.toList}}
    return if incremental then data.setObjVal! "cachedBodies" (toJson cached) else data

/-- Only linkage and cache decisions cross into the build driver. Keep
    each recipe encoded until Core consumes it, even on a partial replan. -/
private def publishPlan (output : String) (plan : LinkPlan) : IO Json := do
  let units ← IO.FS.withFile (output ++ ".recipes") .write fun h => do
    let mut units := #[]
    for r in plan.units do
      h.putStrLn (toJson r).compress
      let mut calls : Std.HashSet String := {}
      for body in r.bodies do
        if let some (.linked w) := body.decl.nativeLeaf then calls := calls.insert w.symbol
      units := units.push <| Json.mkObj [
        ("symbol",toJson r.symbol), ("root",toJson r.roots.head!.1), ("host",toJson r.host),
        ("runtime",toJson r.runtime), ("imports",toJson r.imports), ("state",toJson r.stateType),
        ("calls",toJson calls.toList.mergeSort)]
    return units
  return (toJson {plan with units := []}).setObjVal! "units" (.arr units)

private def run (mode input output : String) : IO PUnit := do
  let data ← match mode with
    | "admit" => do
      let request : AdmissionRequest ← read input
      let r := request.toSourceRequest
      let deps ← r.imports.mapM (fun f => read (α := Unit) f)
      let mut old := #[]
      let mut encoded : Std.HashMap String (String × Option Json) := {}
      if let some f := r.previous then
        let lines ← IO.FS.lines f
        for h : i in [:lines.size:2] do
          let line := lines[i]
          let (name,frame,details) ← IO.ofExcept (JsonInput.parse line >>= fromJson? (α := MemoHeader))
          let some key := lines[i+1]? | throw (IO.userError s!"missing admission key for {name}")
          old := old.push (name,⟨frame,.stored key⟩)
          encoded := encoded.insert name (line,details)
      let ⟨result,modules,paths,prepared,_⟩ ← admitSources r deps old.toList
      let rules := prepared.rules
      let clients := result.image.members.filterMap fun m =>
        m.signature.linkageOrigin.map fun _ =>
          (m.signature.name,toJson (clientSignature m.signature))
      let clientNames := Std.HashSet.ofList (clients.map Prod.fst)
      let ranges := rules.filterMap fun c =>
        let entry := c.ranges.filter (·.when == "entry")
        if !entry.isEmpty && clientNames.contains c.name then some (c.name,toJson entry) else none
      let mut missingCalls : Std.HashSet String := {}
      let mut moduleNames : Std.HashSet String := {}
      for info in prepared.infos do
        for (_,name) in info.aliases do moduleNames := moduleNames.insert name
      for m in modules do
        for d in m.declarations do
          if let "import" :: name :: _ := d.words then moduleNames := moduleNames.insert name
          for name in d.missingCalls?.getD [] do
            missingCalls := missingCalls.insert name
      let data ← publishAdmission output result encoded (request.reuseBodies.getD false)
      pure <| data.mergeObj (Json.mkObj [("files",toJson paths),("logical",prepared.logical),
        ("moduleNames",toJson moduleNames.toList),("interfaceTypes",toJson (interfaceTypes result.image)),
        ("logicalUses",toJson prepared.uses),("missingCalls",toJson missingCalls.toList),("entryRanges",Json.mkObj ranges),("clientSignatures",Json.mkObj clients)])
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
      if let some m := (units.flatMap (·.members)).find? (·.body.isNone) then
        throw (IO.userError s!"Reference requires a checked body for {m.signature.name}")
      let checked ← IO.ofExcept (link units)
      let abi ← IO.ofExcept (Opt.ProbeABI.prepare checked {root := r.root, inputs := r.inputs})
      let words := abi.arguments.toArray.map fun a => match a.input with
        | .word n => some n | _ => none
      if r.entryRanges.any (!·.accepts words) then pure abi.refused
      else IO.ofExcept (abi.reference checked r.root)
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
      let paths : List (String × String) ← read input
      let jobs ← paths.mapM fun (src,dst) => IO.asTask (emit src dst)
      let sizes ← (jobs.map Task.get).mapM IO.ofExcept
      return ← IO.FS.writeFile output (toJson (sizes.filterMap id)).compress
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
