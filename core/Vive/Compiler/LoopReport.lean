-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.CommandSource
import Vive.Compiler.LoopProfile
import Vive.Compiler.LoopReport.Profiles
import Vive.Compiler.Opt.Selection
import Vive.Core.Foreign.Origins
import Vive.Core.Native.Callable
import Vive.Core.Tabulate
import Vive.JsonOutput
import Vive.Surface.Driver.SignatureJson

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

private structure Instance where
  worker : Native.WorkerPlan
  source : Option ProcInstance
  linked : Option ProcInstance

private def Instance.symbol (i : Instance) := i.worker.proc.decl.name
private def Instance.label (i : Instance) (types : Surface.Frame.TypeNames) :=
  i.source.map (types.call ∘ ProcInstance.spelling)

private def Instance.matchesName (i : Instance) (n : String) :=
  n == i.symbol || i.source.any (Opt.matchesInstance n) || i.linked.any (Opt.matchesInstance n)

private def Instance.json (i : Instance) (types : Surface.Frame.TypeNames) :=
  object [("symbol",encode i.symbol), ("source",encode (i.source.map (·.name))),
    ("typeArguments",encode (i.source.map (fun s => s.types.map (types.resolve ∘ Ty.spelling))))]

/-- Resolve the type and call-context origin once, before expanding the
    requested worker into its ordinary and guarded profiles. -/
private def instances (input : Opt.Root) (r : Request) (policy : PolicyFile) (options : Optimizer.Options) :
    Result (List Instance) := do
  let (graph,renamed) ← input.concrete.get
  checkForeignOrigins graph r.trusted
  let entry ← Native.prepareCallable graph input.name "vive_loop_entry" false false policy options
  let plan := entry.lowering.planWorkers (PreparedTables.empty.words entry.lowering.graph) (fun _ => none)
  let origin := InstanceNames.reader renamed
  return plan.workers.map fun w =>
    let name := (w.callContext.map (·.source)).getD w.proc.decl.name
    let linked := origin.get name
    let source := linked.map fun i => {i with name := w.proc.decl.sourceName}
    ⟨w,source,linked⟩

private def envelope (r : Request) (status : String) (fields : List (String × JsonOutput.Value)) :=
  object ([("root",encode r.root), ("requestedInstance",encode r.instanceName),
           ("target",encode "c"), ("goal",encode r.goal.name),
           ("status",encode status)] ++ fields)

private def failure (r : Request) (status diagnostic : String) (details : List (String × JsonOutput.Value) := []) : IO UInt32 := do
  if r.json then IO.println (envelope r status (("diagnostic",encode diagnostic) :: details)).compress
  else IO.eprintln diagnostic
  return 1

def runChecked (input : Opt.Root) (r : Request) (policy : PolicyFile) (options : Optimizer.Options := {})
    (write : String → IO Unit := IO.println) : IO UInt32 := do
  match instances input r policy options with
  | .error msg => failure r "export-error" msg
  | .ok all =>
    let types : Surface.Frame.TypeNames := ⟨Surface.Driver.preferredNames input.types.bindings⟩
    let display := fun i : Instance => (i.label types).getD i.symbol
    let details := if r.json then
      [("preparedInstances",encode (all.map Instance.symbol)), ("sourceInstances",encode (all.map (·.json types)))]
      else []
    let rows := r.instanceName.elim all fun name =>
      let selector := input.selector name
      all.filter (·.matchesName selector)
    if let some n := r.instanceName then
      if rows.isEmpty then
        let names := String.intercalate ", " (all.map display)
        return ← failure r "missing-instance" s!"'{n}' is absent from export root '{r.root}'. Prepared instances: {names}" details
    if r.json then
      let profiles := rows.flatMap fun i =>
        (workerViews i.worker r.goal).map (·.json (i.label types))
      write (envelope r "ok" (("profiles",encode profiles) :: details)).compress
    else
      write s!"C export {r.root}, {r.goal.name}"
      for i in rows do
        for v in workerViews i.worker r.goal do v.write (display i) write
    return 0

def run (path : String) (r : Request) : IO UInt32 := do
  let (files,program) ← try
      let files := (← CommandSource.capture path).files
      pure (files, ← checkFiles files)
    catch e => return ← failure r "input-error" (toString e)
  let trusted ← try r.trusted.mapM fun (file : String) => do
      if file.startsWith "asm:" || file.startsWith "region:" then return file
      System.FilePath.toString <$> IO.FS.realPath file
    catch e => return ← failure r "input-error" (toString e)
  let policy ← try loopPolicy catch e => return ← failure r "input-error" (toString e)
  match Opt.Root.inFile program files r.root with
  | .error msg => failure r "export-error" msg
  | .ok entry => runChecked entry {r with trusted} policy

def command (args : List String) : IO UInt32 := do
  let path :: root :: options := args | IO.eprintln usage; return 2
  let some r := parse {root} options | IO.eprintln usage; return 2
  run path r

end Vive.Compiler.LoopReport
