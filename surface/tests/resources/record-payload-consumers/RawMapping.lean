-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend

open Vive.Surface

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def source := "module raw_payload; domain Gate=0..1; domain P=2..9; domain Score=0..99; record Pair { left:P; right:P; } produce(gate:Gate)->Result[Pair,Gate] { return Ok(Pair(2,9)); } pub run(gate:Gate)->Score { selected:Score := match produce(gate) { Ok(pair) => Score(pair.left)*10+Score(pair.right); Err(code) => Score(code); }; return selected; }"

def main (args : List String) : IO UInt32 := do
  let [packet] := args
    | throw (IO.userError "usage: RawMapping.lean PACKET_DIRECTORY")
  -- Genuine existing resource-free admission supplies declarations/layouts.
  -- The supported source overlay does not modify the frozen actor on disk.
  let graph <- ModuleGraph.load (System.FilePath.mk packet / "result-control.vive") (some source)
  let admitted <- IO.ofExcept (Frontend.admit graph)
  let env := admitted.checked.types
  require (env.resources.isEmpty && env.ownerTypes.isEmpty && env.privateCarriers.isEmpty)
    "ordinary control unexpectedly has mapping/owner authority"
  require (Ownership.copyableRecordShape env (.named "Pair") &&
    Ownership.copyableMatchField env (.named "Pair")) "actual scalar-leaf payload control did not admit"
  -- Negative contexts ONLY: preserve the actual validated record/layout facts,
  -- but add an unrelated mapping without any real Source resource declaration.
  -- No admission proof, checked function or resources flag is fabricated.
  let ownerOnly := {env with ownerTypes := env.ownerTypes.insert "Unrelated" "Physical"}
  let carrierOnly := {env with privateCarriers := env.privateCarriers.insert "Unrelated" "Physical"}
  require (!Ownership.copyableMatchField ownerOnly (.named "Pair"))
    "owner-map-only context granted payload permission"
  require (!Ownership.copyableMatchField carrierOnly (.named "Pair"))
    "carrier-map-only context granted payload permission"
  IO.println "PASS actual resource-free payload admission; owner/carrier mapping-only payload contexts remain denied"
  return 0
