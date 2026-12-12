-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Reference.Host
import Vive.ScopedTraversal
import Lean.Data.Json

open Lean Vive.Core

structure Case where
  size : Nat
  deny : Bool
  deriving FromJson

def main (args : List String) : IO Unit := do
  let [source, casesFile] := args | throw (IO.userError "expected SOURCE CASES.json")
  let cases : Array Case ← IO.ofExcept <| fromJson? (← IO.ofExcept <| Json.parse (← IO.FS.readFile casesFile))
  let p ← Vive.Compiler.load source
  let entry ← IO.ofExcept <| prepareHostEntry p "traverse"
  unless (Vive.ScopedTraversal.check .read).isNone && (Vive.ScopedTraversal.check .write).isSome do
    throw (IO.userError "unexpected Plan mode admission")
  let mut rows := #[]
  for case in cases do
    -- Compare the sampled geometry only; this does not bind a Source site to Plan.
    unless Vive.ScopedTraversal.cut case.size 1 == case.size / 2 do
      throw (IO.userError "one-join geometry differs from the width-one model")
    let input := ByteArray.mk ((List.range case.size).toArray.map fun i => (37 * i + 11).toUInt8)
    let (r, regions) ← IO.ofExcept <| entry.runObserved [.mutbytes input] 10000 {admitParallel := !case.deny}
    unless r.fault.isNone && r.allocationsAttempted == 0 && r.elementsHeld == 0 do
      throw (IO.userError s!"unexpected Reference fault or allocation: {repr r}")
    let #[region] := regions | throw (IO.userError "expected exactly one byte region")
    rows := rows.push <| Json.mkObj [("ok", toJson r.ok),
      ("outputs", toJson (r.outputs.map (·.2.toNat))), ("bytes", toJson (region.data.map (·.toNat)))]
  IO.println (Json.arr rows).compress
