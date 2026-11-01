-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Native.WorkerBody

namespace Vive.Values.Native

open Vive.C (Statement)
open Instructions

/-- Materialize each bank by address. Reordering actuals reorders these
    addresses alongside the data operands. Private banks live for one call. -/
private def frameWorker (graph : Checked) (e : Emitter) : Result String := do
  if let some symbol := e.proc.decl.foreignSymbol then
    return e.foreignBody (procName e.layout.namePrefix e.names e.proc.decl.name) symbol graph.records
  let code ← e.proc.reachable
  let plans ← e.cleanups code
  let sites ← (Parallel.gates e.proc).mapM (Parallel.site e.proc)
  let helpers ← sites.mapM (e.joinTrampoline graph)
  let body ← code.filterMapM fun (ins,pc) => do
    if sites.any (·.inside pc) then return none
    let stmt ← match ins with
      | .ret ok => pure <| Statement.text (if ok then "return true;" else "return false;")
      | .fault => e.faultJump plans pc []
      | .jump dst => pure (go dst)
      | .step op yes no => emitOp graph e plans pc op yes no none {} false
    return some (Statement.mark (label pc) ++ " " ++ stmt)
  let exits ← plans.zipIdx.mapM fun (plan,i) => do
    let drops ← plan.mapM fun slot => do return e.layout.drop (← e.typeAt slot) (e.place slot)
    return Statement.mark ("F" ++ toString i) ++ " " ++ String.intercalate " " (drops ++ ["return -1;"])
  let locals := e.proc.decl.locals.zipIdx.filterMap fun (s,j) =>
    let i := e.argumentCount + j
    if let some (.literal b) := s.byteSource then some (e.byteLiteralDecl i b)
    else if s.byteSource.isSome then none else some s!"  {e.layout.ctype s.ty} {e.place i};"
  let function := C.function (e.prototype "_frame")
    (locals.map Statement.text ++ [go 0] ++ body ++ exits)
  let count := e.proc.decl.locals.length
  let indices := List.range e.argumentCount
  let pointers := indices.map e.bank ++ (List.range count).map (fun i => s!"&locals[{i}]")
  let full := if count == 0 then "banks" else "frame"
  let call := procName e.layout.namePrefix e.names e.proc.decl.name ++ "_frame(" ++
    String.intercalate ", " (full :: indices.map (fun i => s!"a{i}")) ++ ")"
  let invoke := if count == 0 then [s!"  return {call};"] else
    [s!"  struct vive_row locals[{count}]" ++ " = {0};", s!"  vive_init_private(locals, {count});",
     "  struct vive_row *frame[] = {" ++ String.intercalate ", " pointers ++ "};",
     s!"  int status = {call};",s!"  vive_dispose(locals, {count});","  return status;"]
  return String.intercalate "\n\n" (helpers ++ [function,C.function (e.prototype) (invoke.map Statement.text)])

def emitFrameWorkers (graph : Checked) (layout : Layout) (names faulty : List String)
    (ieee : Bool) (inputs : InputPlan) : Result (List String) := do
  let emitters := graph.procs.map fun proc => ({layout, names, faulty, fpEnvironment := ieee, proc
                                                valueInputs := inputs[proc.decl.name]?.getD []
                                                inputsByName := inputs, ranges := {}} : Emitter)
  let definitions ← emitters.mapM (frameWorker graph)
  return String.intercalate "\n" (emitters.map (fun e => e.prototype ++ ";")) :: definitions

end Vive.Values.Native
