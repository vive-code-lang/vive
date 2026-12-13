-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Call
import Vive.Compiler.ValueABI

/-! Compare the direct C export with its selected word worker. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler.ValueABI (words)
open Vive.Compiler.ValueABI.Rendered (Call Schema)

variable {sig : Schema}

def run (c : Call sig graph root style action mode) (w : Vive.Compiler.ValueABI.Words)
    (dst : Destinations) (caller : Store) (fuel : Nat) : TupleResult :=
  runTuple c.text c.body.image.definition.text (args w sig.arity) dst caller fuel c.product.unit.definitions

variable (c : Call sig graph root style action mode)

theorem definitions :
    ∃ product, action = .ok product ∧ c.text ∈ product.unit.definitions ∧
      c.body.image.definition.text ∈ product.unit.definitions ∧
      Parser.Tuple.parse c.text = some c.public_.adapter ∧
      Parser.parseWorker c.body.image.definition.text = some c.body.image.definition.worker ∧
      c.public_.adapter.target = c.body.image.definition.worker.name := by
  exact ⟨c.product,c.emitted,List.mem_of_getLast? c.last,c.body.image.definition.member,
    c.public_.parsed,c.body.image.definition.parsed,c.body.called.1⟩

private theorem allowed (w : Vive.Compiler.ValueABI.Words) :
    admitted (c.public_.adapter.lookup (args w sig.arity)) c.public_.adapter.checks = some true := by
  rw [c.public_.shape.checks]
  rfl

/-- At every budget the selected Reference worker and its actual C
export agree on status and initialized public results. -/
theorem direct_within (objects : Objects c.public_.adapter dst caller)
    (ranges : DestinationsOK c.public_.adapter dst) (fuel : Nat) :
    ∃ i, fuel ≤ i ∧ i ≤ fuel*mode.width ∧ Behavior style dst caller sig.arity sig.width m
      (exec graph policy i (frame c.body.image.proc (sig.args w)) [] m)
      (run c w dst caller fuel) :=
  behavior_within c.public_ c.body (allowed c w) objects ranges fuel

theorem direct (c : Call sig graph root style action) (objects : Objects c.public_.adapter dst caller)
    (ranges : DestinationsOK c.public_.adapter dst) (fuel : Nat) :
    Behavior style dst caller sig.arity sig.width m
      (exec graph policy fuel (frame c.body.image.proc (sig.args w)) [] m)
      (run c w dst caller fuel) :=
  behavior c.public_ c.body (allowed c w) objects ranges fuel

theorem invalid_destination (bad : ¬DestinationsOK c.public_.adapter dst) (fuel : Nat) :
    run c w dst caller fuel = declined style sig.width caller := by
  have deny := mt (range_decision _ c.public_.shape.ranges).mp bad
  simp only [run,runTuple,c.public_.parsed,c.body.image.definition.parsed,TupleAdapter.invoke,TupleAdapter.start,
    if_pos c.body.called,allowed,if_neg deny]
  exact Shape.refused c.public_.shape

end ViveProofs.ABI.Tuple
