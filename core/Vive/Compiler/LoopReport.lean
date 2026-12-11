-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.LoopProfile
import Vive.Compiler.LoopReport.Profiles
import Vive.Core.Foreign.Origins
import Vive.Core.Native.Callable
import Vive.Core.Tabulate

/-! Prepare an export and resolve the requested source instance before reporting its workers. -/
namespace Vive.Compiler.LoopReport

open Core Core.Loops
open JsonOutput (encode object)

def usage := "vive loops FILE ROOT [--proc INSTANCE] [--target c] [--goal speed|size] [--json] [--trust-foreign-module FILE]"

structure Request where
  root : String
  instanceName : Option String := none
  goal : Goal := .speed
  json : Bool := false
  trusted : List String := []

def parse (r : Request) : List String → Option Request
  | [] => some r
  | "--proc" :: n :: more => parse {r with instanceName := some n} more
  | "--target" :: "c" :: more => parse r more
  | "--goal" :: goal :: more => Goal.parse? goal >>= fun g => parse {r with goal := g} more
  | "--json" :: more => parse {r with json := true} more
  | "--trust-foreign-module" :: path :: more => parse {r with trusted := path :: r.trusted} more
  | _ => none

private def views (program graph : Checked) (r : Request) (policy : PolicyFile) (options : Optimizer.Options) : Result (List WorkerView) := do
  checkForeignOrigins graph r.trusted
  let entry ← Native.prepareCallable graph r.root "vive_loop_entry" false false policy options
  let tables := PreparedTables.forExports program false
  let kernels := tables.mapSuccess LinearByteFold.Analysis.ofWords
  let plan := entry.lowering.planWorkers (tables.words entry.lowering.graph) kernels.find?
  return workerViews plan r.goal

private def envelope (r : Request) (status : String) (fields : List (String × JsonOutput.Value)) :=
  object ([("root",encode r.root), ("requestedInstance",encode r.instanceName),
           ("target",encode "c"), ("goal",encode (Report.name r.goal)),
           ("status",encode status)] ++ fields)

private def failure (r : Request) (status diagnostic : String) (details : List (String × JsonOutput.Value) := []) : IO UInt32 := do
  if r.json then IO.println (envelope r status (("diagnostic",encode diagnostic) :: details)).compress
  else IO.eprintln diagnostic
  return 1

def runChecked (program : Checked) (r : Request) (policy : PolicyFile) (options : Optimizer.Options := {})
    (write : String → IO Unit := IO.println) : IO UInt32 := do
  let preparation : Result _ := do
    let (graph,renamed) ← program.reachableNamed r.root
    return (← views program graph r policy options, renamed)
  match preparation with
  | .error msg => failure r "export-error" msg
  | .ok (all,renamed) =>
    let instances := (all.map (·.worker.proc.decl.name)).eraseDups
    let origins := Std.HashMap.ofList (renamed.map Prod.swap)
    let originals := program.proceduresByName
    let contexts := Std.HashMap.ofList (all.filterMap fun v =>
      v.worker.callContext.map fun choice => (v.worker.proc.decl.name, choice))
    let source := fun symbol =>
      let origin := (contexts[symbol]?.map (·.source)).getD symbol
      origins[origin]? <|> originals[origin]?.map fun _ => (⟨origin,[]⟩ : ProcInstance)
    let sourceRows := instances.map fun n => object [("symbol",encode n),
      ("source",encode ((source n).map (·.name))),
      ("typeArguments",encode ((source n).map (fun i => i.types.map Ty.spelling)))]
    let details := [("preparedInstances",encode instances), ("sourceInstances",encode sourceRows)]
    let rows := all.filter fun v =>
      let symbol := v.worker.proc.decl.name
      r.instanceName.all fun wanted => wanted == symbol || (source symbol).any (fun i => wanted == i.name || wanted == i.spelling)
    if let some n := r.instanceName then
      if rows.isEmpty then
        let names := instances.map fun symbol => ((source symbol).map ProcInstance.spelling).getD symbol
        return ← failure r "missing-instance" s!"'{n}' is absent from export root '{r.root}'. Prepared instances: {String.intercalate ", " names}" details
    if r.json then
      let profiles := rows.map fun v => v.json ((source v.worker.proc.decl.name).map ProcInstance.spelling)
      write (envelope r "ok" (("profiles",encode profiles) :: details)).compress
    else
      write s!"C export {r.root}, {Report.name r.goal}"
      for v in rows do
        let origin := ((source v.worker.proc.decl.name).map ProcInstance.spelling).getD v.worker.proc.decl.name
        v.write origin write
    return 0

def run (path : String) (r : Request) : IO UInt32 := do
  let program ← try load path catch e => return ← failure r "input-error" (toString e)
  let trusted ← try r.trusted.mapM fun (file : String) => do
      if file.startsWith "asm:" || file.startsWith "region:" then return file
      System.FilePath.toString <$> IO.FS.realPath file
    catch e => return ← failure r "input-error" (toString e)
  let policy ← try loopPolicy catch e => return ← failure r "input-error" (toString e)
  runChecked program {r with trusted} policy

def command (args : List String) : IO UInt32 := do
  let path :: root :: options := args | IO.eprintln usage; return 2
  let some r := parse {root} options | IO.eprintln usage; return 2
  run path r

end Vive.Compiler.LoopReport
