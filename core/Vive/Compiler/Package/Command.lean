-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Refinements
import Vive.Compiler.Opt.ProbeABI
import Vive.Core.Declarations.Projection
import Vive.JsonInput
import Vive.Surface.Package.Sources
import Vive.Surface.Package.Signature

namespace Vive.Compiler.Package
open Lean Core

structure SourceRequest where
  identity : String
  directory : String
  sources : List String
  logicalModules : Option (List Surface.Package.ModuleSpec) := none
  logicalImports : Option (List Json) := none
  providers : List (String × String) := []
  imports : List String := []
  previous : Option String := none
  deriving FromJson

/-- Logical APIs are read from the normally admitted root package header. -/
structure SignatureRequest where
  identity : String
  logical : Json
  entry : Option String := none
  deriving FromJson

structure LinkRequest where
  packages : List String
  exports : List Export
  trusted : List String := []
  optimize : Bool := true
  debugInfo : Option Bool := none
  sourceDirs : Option (List (String × String)) := none
  objectCalls : List (String × List String) := []
  archiveWorkers : List String := []
  deriving FromJson

structure RunRequest where
  packages : List String
  root : String
  inputs : List String
  entryRanges : List WordContract := []
  deriving FromJson

private def read [FromJson α] (file : String) : IO α := do
  IO.ofExcept (fromJson? (← JsonInput.readFile file))

private def declarations (units : List Unit) : Result Declarations.Interface := do
  let checked ← link units
  let rows := Std.HashMap.ofList ((units.flatMap (·.members)).map fun m => (m.signature.name,m.requirements))
  return Declarations.ofChecked checked rows

/-- Feed dependency declarations into the same signature scope as source files.
    Final package visibility includes the shared module interface's restrictions. -/
private def dependencyCalls (deps : List Unit) : Result Surface.Frame.Callables := do
  let mut calls := {}
  for dep in deps do
    let publicNames := Std.HashSet.ofList (dep.members.filterMap fun m =>
      if m.signature.isPrivate then none else some m.signature.name)
    for file in dep.headers do
      for d in file.declarations do
        let some p := d.procedure | continue
        let (name,c) ← Surface.Frame.Callable.ofProcedure d.header p
        if d.isPrivate then calls := calls.hide name d.header
        else if publicNames.contains name then calls := calls.insert name c
  for dep in deps do
    for (name,row) in dep.methods do
      let some c := calls.find? name | continue
      if c.frame.member.isNone then continue
      for (types,_) in row.targets do
        let key := c.memberKey types.head!.spelling
        calls := {calls with associated := calls.associated.insert key (.ordered (types.tail!.map Core.Ty.spelling))}
  return calls

private def loadSources (r : SourceRequest) (deps : List Unit) : IO (List Source.Module × List String × Surface.Package.Prepared) := do
  let root ← IO.FS.realPath r.directory
  let dir := root.toString ++ "/"
  let mut choices := {}
  for (a,b) in r.providers do
    choices := choices.insert (← IO.FS.realPath (dir ++ a)).toString (← IO.FS.realPath (dir ++ b)).toString
  let specs := r.logicalModules.getD []
  let prepared ← if specs.isEmpty then pure {} else do
    let inputs ← Surface.Package.inputFiles root r.identity r.sources specs (r.logicalImports.getD []) choices
    let provider ← if inputs.usesProvider then
      pure (some (Surface.Provider.Catalog.ofInterface (← IO.ofExcept (declarations deps))))
    else pure none
    IO.ofExcept (Surface.Package.prepare inputs provider)
  let mut modules := #[]
  let mut paths := prepared.paths ++ (r.providers.flatMap (fun (a,b) => [dir++a,dir++b])).toArray
  let mut logical : Std.HashMap String (Surface.Package.SourceInfo × Surface.Package.Names) := {}
  for info in prepared.infos do
    let ctx ← IO.ofExcept (info.names prepared.scope)
    let ctx := {ctx with privateNames := prepared.privateNames.getD info.disk {}}
    logical := logical.insert (← IO.FS.realPath (root / info.disk)).toString (info,ctx)
  let origin := fun (path : String) => r.identity ++ "/" ++ path.drop dir.length
  let mut supplied := []
  for (disk,text) in prepared.coreText do
    supplied := ((← IO.FS.realPath (root / disk)).toString,text) :: supplied
  let roots := r.sources ++ prepared.coreText.toList.map Prod.fst
  let symbol := fun (path name : String) => (logical[path]?).elim name fun (_,ctx) => ctx.local name
  let files ← Source.loadRoots (roots.map fun s => root / System.FilePath.mk s) supplied choices prepared.frames
    (seed := ← IO.ofExcept (dependencyCalls deps)) (symbol := symbol)
  let mut shapes : Surface.Frame.RecordShapes := {}
  for dep in deps do
    for file in dep.headers do
      for d in file.declarations do shapes := shapes.add d.header.words
  for (_,p) in prepared.frames do
    for d in p.unit.declarations do shapes := shapes.add d.header.words
  let mut associated := files.publicCalls.associated
  let mut frameImports := files.frameImports
  for (path,_,ctx) in logical do
    if let some env := frameImports[path]? then
      let calls := prepared.frameScope ctx files.publicCalls env.calls
      if let some frame := files.frames[path]? then
        let own ← IO.ofExcept (Source.FrameInterface.ofModule frame.unit)
        associated ← IO.ofExcept (Surface.Frame.Interface.index (calls.withLocals own.calls) own.calls.associated associated)
      let visible := env.shapes.fold (fun all name shape => all.insert name shape) shapes
      frameImports := frameImports.insert path {env with calls,shapes := visible}
  if !associated.isEmpty then
    frameImports := frameImports.map fun _ env => {env with calls := {env.calls with associated}}
  let files := {files with frameImports}
  paths := paths ++ files.sourcePaths
  let mut compiled := prepared.compiled
  let locate := fun path (d : Source.Declaration) =>
    let site := fun (l : Source.Line) => {l with file := path}
    {d with header := site d.header,body := d.body.map site}
  for (path,src) in files.texts do
    unless path.startsWith dir do
      throw (IO.userError s!"{path}: source lies outside package '{r.identity}'; declare the dependency in vive.toml")
    let m ← IO.ofExcept (files.moduleAt path src (some (origin path)))
    let m := {m with dependencies := (files.dependencies.getD path []).map origin}
    if let some (_,ctx) := logical[path]? then
      let m ← IO.ofExcept (Surface.Package.linkCore ctx m)
      let values := compiled[ctx.file]?.map (·.declarations) |>.getD #[]
      compiled := compiled.erase ctx.file
      let m := {m with declarations := m.declarations ++ values.map (locate m.file)}
      modules := modules.push m
    else modules := modules.push m
  for info in prepared.infos do
    if let some m := compiled[info.disk]? then
      let path := some (r.identity ++ "/" ++ info.disk)
      let m := {m with file := path, declarations := m.declarations.map (locate path)}
      modules := modules.push m
  let mut seen : Std.HashSet String := {}
  let mut distinct := #[]
  for p in paths do
    unless seen.contains p do
      seen := seen.insert p
      distinct := distinct.push p
  return (modules.toList,distinct.toList,prepared)

private def run (mode input output : String) : IO PUnit := do
  let data ← match mode with
    | "admit" => do
      let r : SourceRequest ← read input
      let deps ← r.imports.mapM (fun f => read (α := Unit) f)
      let (modules,paths,prepared) ← loadSources r deps
      let old ← r.previous.elim (pure []) (fun f => read f)
      let infos := prepared.infos.toList
      let rules := prepared.rules
      let origins := Std.HashMap.ofList (infos.flatMap fun input =>
        input.functions.map fun name => (name, r.identity ++ "/" ++ input.origin))
      let hidden := Std.HashSet.ofList (infos.flatMap (·.privateMembers))
      let contracts := Std.HashMap.ofList (rules.map fun c => (c.name,c))
      let surface := Std.HashSet.ofList (infos.flatMap fun o => if o.authoredSurface then o.functions else [])
      let refine := fun (q : CheckedProc) (total : Std.HashSet String) => show Result CheckedProc from do
        if surface.contains q.decl.name then
          if let some c := contracts[q.decl.name]? then
            if c.split then
              checkSplit q c (SSA.WordFacts.contextOf q #[]) total contracts
              return {q with excludesExplicitFault := true}
        return q
      let result ← IO.ofExcept (admit r.identity modules deps old origins hidden refine)
      unless rules.isEmpty do
        let members := result.image.members ++ deps.flatMap (·.members)
        let sigs := SSA.signatures (members.map (·.signature))
        for m in result.image.members do
          if let some body := m.body then
            let p := body.open sigs
            IO.ofExcept (checkRefinements p contracts (!surface.contains p.decl.name) m.abi.parallel)
      let clients := result.image.members.filterMap fun m =>
        m.signature.linkageOrigin.map fun _ =>
          (m.signature.name,toJson (clientSignature m.signature))
      let clientNames := Std.HashSet.ofList (clients.map Prod.fst)
      let ranges := rules.filterMap fun c =>
        let entry := c.ranges.filter (·.when == "entry")
        if !entry.isEmpty && clientNames.contains c.name then some (c.name,toJson entry) else none
      let mut missingCalls : Std.HashSet String := {}
      for m in modules do
        for d in m.declarations do
          for name in d.missingCalls?.getD [] do
            missingCalls := missingCalls.insert name
      pure <| (toJson result).mergeObj (Json.mkObj [("files",toJson paths),("logical",prepared.logical),
        ("logicalUses",toJson prepared.uses),("missingCalls",toJson missingCalls.toList),("entryRanges",Json.mkObj ranges),("clientSignatures",Json.mkObj clients)])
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
      let checked ← IO.ofExcept (link units)
      let facts := Std.HashMap.ofList <| (units.flatMap (·.members)).filterMap fun m => m.effects.map (m.abi.symbol,·)
      let (recipes,reads) ← IO.ofExcept (plan checked r.exports r.trusted facts r.optimize (.ofList r.objectCalls)
        (.ofList r.archiveWorkers) (if r.debugInfo == some true then some (r.sourceDirs.getD []) else none))
      pure (Json.mkObj [("units",toJson recipes),("reads",toJson reads)])
    | "emit" => do
      let r : Recipe ← read input
      let product ← IO.ofExcept (render r)
      IO.FS.writeFile output product.code
      IO.FS.writeFile (output ++ ".remarks") (toJson product.remarks).compress
      if let some header := product.header then IO.FS.writeFile (output ++ ".h") header
      return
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
      IO.eprintln "packageCore serve | admit|signature|refresh|declarations|run|inspect|plan|emit REQUEST OUTPUT"
      return (2 : UInt32)
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Package
