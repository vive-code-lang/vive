-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Native
import Vive.JsonInput

namespace Vive.Compiler.Package
open Lean Core

structure SourceRequest where
  identity : String
  directory : String
  sources : List String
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

private def read [FromJson α] (file : String) : IO α := do
  IO.ofExcept (fromJson? (← JsonInput.readFile file))

private def loadSources (r : SourceRequest) : IO (List Source.Module × List String) := do
  let dir := (← IO.FS.realPath r.directory).toString ++ "/"
  let mut modules := #[]
  let mut paths := (r.sources.map (dir ++ ·) ++ r.providers.flatMap (fun (a,b) => [dir++a,dir++b])).toArray
  let origin := fun (path : String) => r.identity ++ "/" ++ path.drop dir.length
  let mut choices := {}
  for (a,b) in r.providers do
    choices := choices.insert (← IO.FS.realPath (dir ++ a)).toString (← IO.FS.realPath (dir ++ b)).toString
  let files ← Source.loadRoots (r.sources.map fun s => System.FilePath.mk (dir ++ s)) [] choices
  for (path,src) in files.texts do
    unless path.startsWith dir do
      throw (IO.userError s!"{path}: source lies outside package '{r.identity}'; declare the dependency in vive.toml")
    paths := paths.push path
    let m ← IO.ofExcept (Source.parse src (some (origin path)))
    for dep in m.imports do
      if dep.endsWith ".vive" then paths := paths.push (((System.FilePath.mk path).parent.getD ".") / dep).toString
    modules := modules.push {m with dependencies := (files.dependencies.getD path []).map origin}
  let mut seen := {}
  let mut distinct := #[]
  for path in paths do
    unless (seen : Std.HashSet String).contains path do
      seen := seen.insert path
      distinct := distinct.push path
  return (modules.toList,distinct.toList)

private def run (mode input output : String) : IO PUnit := do
  let data ← match mode with
    | "admit" => do
      let r : SourceRequest ← read input
      let (modules,paths) ← loadSources r
      let deps ← r.imports.mapM (fun f => read (α := Unit) f)
      let old ← r.previous.elim (pure []) (fun f => read f)
      let result ← IO.ofExcept (admit r.identity modules deps old)
      pure <| (toJson result).mergeObj (Json.mkObj [("files",toJson paths)])
    | "refresh" => do
      let paths : List String ← read input
      let source :: imports := paths | throw (IO.userError "missing package for summary refresh")
      let units ← imports.mapM (fun f => read (α := Unit) f)
      pure <| toJson (← IO.ofExcept (refresh (← read source) units))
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
      IO.eprintln "packageCore serve | admit|refresh|plan|emit REQUEST OUTPUT"
      return (2 : UInt32)
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Package
