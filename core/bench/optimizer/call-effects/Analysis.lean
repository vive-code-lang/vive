import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline
import Vive.Core.Run

open Vive.Core

private def afterCall (input code : Array Instr) (bounded : Nat → Bool) : List (Bool × Option Arg) := Id.run do
  let mut called := false
  let mut loads := #[]
  for pc in [:input.size] do
    match input[pc]! with
    | .step (.call ..) .. => called := true
    | .step (.load ..) .. =>
      if called then
        match code[pc]! with
        | .step (.set _ a) .. => loads := loads.push (true,some a)
        | .step (.load ..) .. => loads := loads.push (bounded pc,none)
        | _ => pure ()
    | _ => pure ()
  return loads.toList

/-- Observe post-call decisions at the same checked PCs in the optimized worker. -/
@[noinline] private def decisions (source : Checked) (name : String) : Result (List (Bool × Option Arg)) := do
  let graph ← lowerKeys source name
  let some input := graph.findProc? name | throw name
  let compiled ← Optimizer.run graph name
  let some worker := compiled.procedures.find? (·.proc.decl.name == name) | throw name
  return afterCall input.code worker.proc.code (worker.inBounds ·)

@[noinline] private def checkLoads (path name : String) (expected : List (Bool × Option Arg)) : IO Unit := do
  let source ← Vive.Compiler.load path
  let actual ← IO.ofExcept (decisions source name)
  unless actual == expected do
    throw (IO.userError s!"{name} post-call loads: got {repr actual}, expected {repr expected}")

def main : IO Unit := do
  -- Each pair is (known in bounds, replacement value). Only the first
  -- program retains its owner, index and result register across the call.
  checkLoads "bench/optimizer/call-effects/histogram.vive" "walk" [(true, some (.reg 8))]
  checkLoads "bench/optimizer/call-effects/invalidation.vive" "exercise" [(true, none), (false, none)]
  checkLoads "bench/optimizer/differential/replace.vive" "main" [(false, none)]
