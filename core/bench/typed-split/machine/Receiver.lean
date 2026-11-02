import Vive.Compiler.Load
import ExchangeMachine
import Vive.Core.Check
import Vive.Frontend

open Vive.Core TypedSplit.MachineWorker

#print axioms TypedSplit.MachineWorker.refused
#print axioms TypedSplit.MachineWorker.accepted

def main (args : List String) : IO UInt32 := do
  let [file] := args | throw (IO.userError "expected authored child package")
  let p ← Vive.Compiler.load file
  let [worker] := p.procs.filter (fun d => d.decl.origin == "<mutslice>")
    | throw (IO.userError "expected the sole generated exchange worker")
  unless worker.decl.args.length == 5 && decide (Vive.Core.Reference.VacantLocals worker 1) do
    throw (IO.userError "unexpected worker frame layout")
  let some ⟨_⟩ := inspect worker.code.toList | throw (IO.userError (reprStr worker.code))
  IO.println s!"checked {p.procs.length} procedures; {worker.decl.name} has five formals, one local and the certified five-instruction body"
  return 0
