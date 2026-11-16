-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.Compiler.Package.Refinements
import Vive.Compiler.Opt.ProbeABI
import Vive.Core.Declarations.Projection
import Vive.JsonInput

namespace Vive.Compiler.Package
open Lean Core

structure SourceOverlay where
  disk : String
  origin : String
  text : String
  lines : Array Nat := #[]
  functions : List String := []
  definitions : List String := []
  privateMembers : List String := []
  deriving FromJson

structure SourceRequest where
  identity : String
  directory : String
  sources : List String
  overlays : Option (List SourceOverlay) := none
  contracts : Option (List CallContract) := none
  providers : List (String × String) := []
  imports : List String := []
  previous : Option String := none
  deriving FromJson

structure LinkRequest where
  packages : List String
  exports : List Export
  trusted : List String := []
  optimize : Bool := true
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

private def loadSources (r : SourceRequest) : IO (List Source.Module × List String × Bool) := do
  let dir := (← IO.FS.realPath r.directory).toString ++ "/"
  let mut modules := #[]
  let mut paths := (r.sources.map (dir ++ ·) ++ r.providers.flatMap (fun (a,b) => [dir++a,dir++b])).toArray
  let mut overlays : Std.HashMap String SourceOverlay := {}
  for input in r.overlays.getD [] do
    overlays := overlays.insert (← IO.FS.realPath (dir ++ input.disk)).toString input
  let origin := fun (path : String) => r.identity ++ "/" ++ path.drop dir.length
  let mut choices := {}
  for (a,b) in r.providers do
    choices := choices.insert (← IO.FS.realPath (dir ++ a)).toString (← IO.FS.realPath (dir ++ b)).toString
  let files ← Source.loadRoots (r.sources.map fun s => System.FilePath.mk (dir ++ s))
    (overlays.toList.map fun (path,input) => (path,input.text)) choices
  for (path,src) in files.texts do
    unless path.startsWith dir do
      throw (IO.userError s!"{path}: source lies outside package '{r.identity}'; declare the dependency in vive.toml")
    paths := paths.push path
    let m := files.atSource path (← IO.ofExcept (Source.parse src (some (origin path))))
    let m : Source.Module := match overlays[path]? with
      | none => m
      | some input =>
        let atSource := fun (ln : Source.Line) =>
          {ln with file := some (r.identity ++ "/" ++ input.disk),
                   number := (input.lines[ln.number-1]?).getD ln.number}
        {m with declarations := m.declarations.map fun (d : Source.Declaration) =>
          {d with header := atSource d.header, body := d.body.map atSource}}
    for dep in m.imports do
      if dep.endsWith ".vive" then paths := paths.push (((System.FilePath.mk path).parent.getD ".") / dep).toString
    modules := modules.push {m with dependencies := (files.dependencies.getD path []).map origin}
  let mut seen := {}
  let mut distinct := #[]
  for path in paths do
    unless (seen : Std.HashSet String).contains path do
      seen := seen.insert path
      distinct := distinct.push path
  return (modules.toList,distinct.toList,!files.authored.isEmpty)

private def run (mode input output : String) : IO PUnit := do
  let data ← match mode with
    | "admit" => do
      let r : SourceRequest ← read input
      let (modules,paths,usesSurface) ← loadSources r
      let deps ← r.imports.mapM (fun f => read (α := Unit) f)
      let old ← r.previous.elim (pure []) (fun f => read f)
      let overlays := r.overlays.getD []
      let rules := r.contracts.getD []
      let origins := Std.HashMap.ofList (overlays.flatMap fun input =>
        input.functions.map fun name => (name, r.identity ++ "/" ++ input.origin))
      let hidden := Std.HashSet.ofList (overlays.flatMap (·.privateMembers))
      let contracts := Std.HashMap.ofList (rules.map fun c => (c.name,c))
      let surface := Std.HashSet.ofList (overlays.flatMap fun o => o.functions.filter (!o.definitions.contains ·))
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
      pure <| (toJson result).mergeObj (Json.mkObj [("files",toJson paths),("usesSurface",toJson usesSurface),
        ("clientSignatures",Json.mkObj clients)])
    | "refresh" => do
      let paths : List String ← read input
      let source :: imports := paths | throw (IO.userError "missing package for summary refresh")
      let units ← imports.mapM (fun f => read (α := Unit) f)
      pure <| toJson (← IO.ofExcept (refresh (← read source) units))
    | "declarations" => do
      let paths : List String ← read input
      let units ← paths.mapM (fun f => read (α := Unit) f)
      let checked ← IO.ofExcept (link units)
      let rows := Std.HashMap.ofList ((units.flatMap (·.members)).map fun m => (m.signature.name,m.requirements))
      IO.FS.writeFile output (Vive.JsonOutput.encode (Declarations.ofChecked checked rows)).compress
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
        (.ofList r.archiveWorkers))
      pure (Json.mkObj [("units",toJson recipes),("reads",toJson reads)])
    | "emit" => do
      let r : Recipe ← read input
      let (c,remarks) ← IO.ofExcept (render r)
      IO.FS.writeFile output c
      IO.FS.writeFile (output ++ ".remarks") (toJson remarks).compress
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
      IO.eprintln "packageCore serve | admit|refresh|declarations|run|inspect|plan|emit REQUEST OUTPUT"
      return (2 : UInt32)
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Package
