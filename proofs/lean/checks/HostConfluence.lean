-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.HostEntry.Confluence

/-! The foreground and child edit adjacent windows. After they join,
    the caller reads one child's byte and overwrites a foreground
    byte. An ordinary child error can follow a partial write. -/
open Vive.Core
open ViveProofs.HostEntry.Confluence

private def args (mode : UInt64) : List HostInput :=
  [.mutbytes ⟨#[10,20,30,40,50,60]⟩,.word 2,.word 17,.word 33,.word 0,.word mode]

private def output (report : RunReport) (regions : Array ByteArray) (result_ : UInt64) (bytes : Array UInt8) :=
  report.ok = true ∧ report.outputs.map Prod.snd = [0,result_] ∧ regions.map ByteArray.data = #[bytes]

private instance (r m n b) : Decidable (output r m n b) := by unfold output; infer_instance

private def Claim (files : Vive.Source.Files) (mode result_ : UInt64) (bytes : Array UInt8) :=
  ∃ p, Vive.Compiler.fromFiles files = .ok p ∧ ∃ c : Selection p "run", ∃ report regions,
    Behavior c (args mode) 200 {} report regions ∧ output report regions result_ bytes

private def check (files : Vive.Source.Files) (mode result_ : UInt64) (bytes : Array UInt8) :
    Result (PLift (Claim files mode result_ bytes)) :=
  match compiled : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok p => do
    let cert ← select p "run"
    match call : runHostObserved p "run" (args mode) 200 with
    | .error why => throw why
    | .ok (report,regions) =>
      if ok : output report regions result_ bytes then
        return ⟨p,compiled,cert,report,regions,cert.files compiled call,ok⟩
      throw "unexpected result of the split and post-join write"

run_cmd
  let files ← Vive.Source.load "../../surface/tests/concurrency/disjoint-byte-modules/source.vive"
  discard <| IO.ofExcept (check files 0 204 #[33,17,33,33,33,33])
  discard <| IO.ofExcept (check files 1 10219 #[33,17,33,40,50,60])
