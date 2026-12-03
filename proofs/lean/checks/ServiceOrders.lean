-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Concurrency.Communication.Service

/-! A transaction waits for a word from a nested publisher. The
    refusal and reconciliation branches have distinct observations,
    each fixed by its configuration. In the second program sending
    and retiring the receiver race for the same FIFO. -/
open Vive.Core
open ViveProofs.Concurrency.Communication.Service

private def race := "import channel
proc main in packet @tx @rx ok packet:word err packet:word
  set packet 7
  fork offer cancel with packet @tx -> offered closed
offered:
  return ok
closed:
  return err
end
proc offer in packet:word @tx ok packet:word err packet:word
  channel.send packet -> sent closed
sent:
  channel.close-tx
  return ok
closed:
  channel.close-tx
  return err
end
proc cancel in @rx ok - err -
  channel.close-rx
  return ok
end"

private def left := List.replicate 10 0
private def right := List.replicate 10 1

private def shows (s part : String) := (s.splitOn part).length > 1

private instance (s part : String) : Decidable (shows s part) := by unfold shows; infer_instance

private def Different :=
  ∃ p, Vive.Compiler.fromSource race = .ok p ∧ ∃ x : Conflict p {} left right,
    shows x.first.val "\"discarded\":[7]" ∧ shows x.second.val "\"sent\":[]"

private def witness : Result (PLift Different) :=
  match compiled : Vive.Compiler.fromSource race with
  | .error why => .error why
  | .ok p => do
    let x ← conflict p {} left right
    if hit : shows x.first.val "\"discarded\":[7]" ∧ shows x.second.val "\"sent\":[]"
      then return ⟨p,compiled,x,hit⟩
    throw "unexpected FIFO receipts"

run_cmd
  let files ← Vive.Source.load "../../core/examples/service.vive"
  discard <| IO.ofExcept (certifyFiles files)
  let recursive ← Vive.Source.load "../../core/bench/optimizer/scratch/fixtures/nested.vive"
  discard <| IO.ofExcept (certifyFiles recursive)
  discard <| IO.ofExcept witness
