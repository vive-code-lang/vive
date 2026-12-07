-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.Native
import Vive.Core.KeyLower
import Vive.Core.Native.Lowering

open Vive.Core

/-- Time the real shared optimizer after admission and specialization. The
    returned count forces the result and identifies which concrete graph ran. -/
@[noinline] private def optimize (graph : Checked) (root : String) : Result Nat := do
  let plan ← Optimizer.run graph root
  return plan.procedures.foldl (fun count worker => count + worker.proc.code.size) 0

@[noinline] private def exportBytes (source : Checked) (root : String) : Result Nat := do
  let emit ← Vive.Compiler.exporter source ["vive_probe"] [] []
  return (← emit root "vive_probe" .external).code.utf8ByteSize

private def clock (rounds : Nat) (action : IO Nat) : IO Unit := do
  let mut witness := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do witness := witness + (← action)
  IO.println s!"{(← IO.monoNanosNow) - start} {witness}"

def main (args : List String) : IO Unit := do
  let [path, root, phase, repeats] := args | throw (IO.userError "expected PATH ROOT PHASE ROUNDS")
  let some rounds := repeats.toNat? | throw (IO.userError "invalid rounds")
  let source ← Vive.Compiler.load path
  let graph ← IO.ofExcept (source.reachable root)
  match phase with
  | "source-load" =>
    clock rounds do return (← Vive.Compiler.load path).procs.length
  | "loaded-c-export" =>
    let input ← IO.mkRef source
    clock rounds do IO.ofExcept (exportBytes (← input.get) root)
  | "source-to-c" =>
    clock rounds do IO.ofExcept (exportBytes (← Vive.Compiler.load path) root)
  | "optimizer" =>
    let input ← IO.mkRef graph
    clock rounds do IO.ofExcept (optimize (← input.get) root)
  | "c-workers" =>
    let decl ← IO.ofExcept (graph.entry root)
    let copied := decl.decl.args.head?.any fun s => s.live && s.ty == .owner
    -- The same timing driver runs in both checkouts of a historical comparison.
    let prepared : Result Native.Lowering := by
      first
      | exact Native.Lowering.prepare graph root "vv_" copied (boundary := .host)
      | exact Native.Lowering.prepare graph root "vv_" copied (admittedByteLoans := true)
    let lowering ← IO.ofExcept prepared
    let input ← IO.mkRef lowering
    clock rounds do
      let rows ← IO.ofExcept (← input.get).definitions
      return rows.foldl (fun n row => n + row.utf8ByteSize) 0
  | _ => throw (IO.userError phase)
