-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Load
import ViveProofs.HostEntry.Confluence

/-! The foreground and child edit adjacent windows. After they join,
    the caller reads one child's byte and overwrites a foreground
    byte. An ordinary child error can follow a partial write. -/
open Vive.Core
open ViveProofs.HostEntry.Confluence

private def args (mode : UInt64) : List HostInput :=
  [.mutbytes ⟨#[10,20,30,40,50,60]⟩,.word 2,.word 17,.word 33,.word 0,.word mode]

private def output (words : List UInt64) (bytes : Array (Array UInt8)) (report : RunReport) (regions : Array ByteArray) :=
  report.ok && report.outputs.map Prod.snd == words && regions.map ByteArray.data == bytes

private def fault (report : RunReport) (regions : Array ByteArray) :=
  report.fault.isSome && report.outputs.isEmpty && report.ownersReleased == #[2,3,1,0] &&
    report.elementsHeld == 0 && regions.map ByteArray.data == #[#[171,0,0,0,21,0,0,9]]

private def Claim (files : Vive.Source.Files) (root : String) (inputs : List HostInput) (accept : RunReport → Array ByteArray → Bool) :=
  ∃ p, Vive.Compiler.fromFiles files = .ok p ∧ ∃ c : Selection p root, ∃ report regions,
    Behavior c inputs 200 {} report regions ∧ accept report regions

private def check (files : Vive.Source.Files) (root : String) (inputs : List HostInput) (accept : RunReport → Array ByteArray → Bool) :
    Result (PLift (Claim files root inputs accept)) :=
  match compiled : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok p => do
    let cert ← select p root
    match call : runHostObserved p root inputs 200 with
    | .error why => throw why
    | .ok (report,regions) =>
      if ok : accept report regions then
        return ⟨p,compiled,cert,report,regions,cert.files compiled call,ok⟩
      throw s!"unexpected schedule-independent result of {root}"

run_cmd
  let files ← Vive.Source.load "../../surface/tests/concurrency/disjoint-byte-modules/partition.vive"
  discard <| IO.ofExcept (check files "run" (args 0) (output [0,204] #[#[33,17,33,33,33,33]]))
  discard <| IO.ofExcept (check files "run" (args 1) (output [0,10219] #[#[33,17,33,40,50,60]]))

  -- On child refusal the parent discards the foreground payload and skips the copy.
  discard <| IO.ofExcept (check files "run" (args 2) fun report regions =>
    !report.ok && report.fault.isNone && report.outputs.isEmpty &&
      regions.map ByteArray.data == #[#[17,17,33,40,50,60]])

  -- The caller faults in an imported clone after collecting both words.
  let joined ← Vive.Source.load "../../core/examples/joined-sibling-fault-receiver/joined.vive"
  discard <| IO.ofExcept (check joined "run" [.word 2,.mutbytes ⟨Array.replicate 8 0⟩] fault)

  -- Nested turns move the right worker’s saved bank through a recursive call.
  let nested ← Vive.Source.load "../../core/bench/optimizer/scratch/fixtures/nested.vive"
  discard <| IO.ofExcept (check nested "main" [] (output [12,13,5,73] #[]))

  -- The two children can each give back their buffer on an ordinary return.
  let refund ← Vive.Compiler.load "../../core/bench/concurrency/owned-channel/outcomes.vive"
  discard <| IO.ofExcept (select refund "outcomes")

  -- Three returns, a launch and a collection take five scheduled turns.
  -- The two explicit calls bring the serial budget to six.
  let empty := "proc idle in - ok - err -
  return ok
end
pub proc pair in - ok - err - !{spawn}
  parallel idle | idle -> done done done done done
done:
  return ok
end"
  let p ← IO.ofExcept (Vive.Compiler.fromSource empty)
  let selected ← IO.ofExcept (select p "pair")
  let graph := selected.lowered.declineAssembly
  let proc := selected.workers.proc
  let root := ViveProofs.Concurrency.Interference.Source.entry graph {} {} proc #[] {}
  let (.returned (.returned true _) ..,_) ← IO.ofExcept (root.run (List.range 5))
    | throwError "empty fork should finish after five turns"
  unless root.time (List.range 5) == 5 do throwError "wrong duration for the empty fork"
  let serial := fun fuel => Reference.Machine.exec graph {} fuel (Reference.Machine.frame proc #[]) [] {}
  unless (serial 6).isOk && !(serial 5).isOk do throwError "wrong serialized fuel for the empty fork"
