-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Run
import Lean.Data.Json

open Lean Vive.Core

private structure Case where
  entry : String
  inputs : List Nat
  publish : Option Nat := none
  deriving FromJson

private def execute (program : Checked) (row : Case) : Result Json := do
  unless row.inputs.all (· < 2^64) do throw "word input out of range"
  let words := row.inputs.map Nat.toUInt64
  let inputs ← match row.publish, words with
    | none, _ => pure (words.map HostInput.word)
    | some size, [a,b] =>
      if size > 8 then throw "destination fixture exceeds its bound" else
      let encoded := (List.range 8).toArray.map fun i => (a >>> (8*i).toUInt64).toUInt8
      pure [.bytes (ByteArray.mk encoded),.mutbytes (ByteArray.mk (Array.replicate size 173)),.word b]
    | _,_ => throw "expected two publication inputs"
  let (result, regions) ← runHostObserved program row.entry inputs
  let bytes := if row.publish.isSome then regions.back?.map (·.data.map UInt8.toNat) else none
  return Json.mkObj [("ok", toJson result.ok), ("words", toJson (result.outputs.map (·.2.toNat))),
    ("fault", toJson result.fault), ("destination", toJson bytes)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one checked input file")
  let program ← Vive.Compiler.load path
  let input ← (← IO.getStdin).getLine
  let rows : Array Case ← IO.ofExcept (Json.parse input >>= fromJson?)
  for row in rows do
    IO.println (← IO.ofExcept (execute program row)).compress
