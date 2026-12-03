-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Placement

/-!
# An observable contract for the caller

Requests name a selected worker and the consequential arguments by value.
Each resumed reply selects the continuation for its ordinary outcome.
Conditions on the reply can distinguish a malformed payload, which traps,
from a well-formed error, including zero. A return specifies its exit bit
and the values published by the caller. `free` ends a prefix contract.
-/

namespace Vive.Compiler.Correspondence.Marked
open Core Reference

inductive Protocol where
  | free
  | enter (inputs : SavedInputs) (round : List Placement → Protocol)
  | unsupported (reason : String)
  | again (values : List Binding)
  | returns (ok : Bool) (outputs : List Binding)
  | call (target : Target) (inputs : List Binding) (next : Bool → Protocol)
  | test (guard : Test) (next : Bool → Protocol)

inductive Arrives (env : Tape) (values : List Binding) : Protocol → List Exchange → Prop where
  | here : Arrives env values (.again values) []
  | call (target : reply.name = name) (args : Fits env inputs reply.args)
      (rest : Arrives env values (next reply.ok) tail) :
      Arrives env values (.call name inputs next) (reply :: tail)
  | test {guard : Test} (value : guard.value env = some answer)
      (rest : Arrives env values (next answer) trace) : Arrives env values (.test guard next) trace

/-- A completed visit restores the inputs of the same lexical round.
This relation records the exact partition of the finite history. -/
inductive Passages (round : Protocol) : Slots → List Exchange → Slots → List Exchange → Prop where
  | nil : Passages round slots calls slots calls
  | cons (reach : Arrives ⟨slots,before ++ tail⟩ values round before)
      (written : Fits ⟨slots,before ++ tail⟩ values next) (more : Passages round next tail last rest) :
      Passages round slots (before ++ tail) last rest

/-- Every path to a recurrent backedge consumes a reply. Other paths
may enter a later loop, terminate or stay suspended at a request. -/
def Protocol.guarded : Protocol → Bool
  | .again _ => false
  | .test _ k => (k false).guarded && (k true).guarded
  | _ => true

theorem Arrives.nonempty (seen : Arrives env values plan calls) (ok : plan.guarded) : calls ≠ [] := by
  induction seen with
  | here => contradiction
  | call => simp
  | @test b _ _ _ _ _ ih =>
    simp only [Protocol.guarded,Bool.and_eq_true] at ok
    cases b
    · exact ih ok.1
    · exact ih ok.2

inductive Allows : Tape → Observation → Protocol → List Exchange → Prop where
  | enter {inputs : SavedInputs} (start : Saved env inputs.values layout slots)
      (visited : Passages (round layout) slots calls last rest)
      (final : Allows ⟨last,rest⟩ point (round layout) rest) :
      Allows env point (.enter inputs round) calls
  | free : Allows env point .free trace
  | returns (written : Fits env outputs out) : Allows env (.returned ok out) (.returns ok outputs) []
  | request (arguments : Fits env inputs args) : Allows env (.request name args) (.call name inputs next) []
  | call (target : reply.name = name) (arguments : Fits env inputs reply.args)
      (rest : Allows env point (next reply.ok) tail) :
      Allows env point (.call name inputs next) (reply :: tail)
  | test {guard : Test} (value : guard.value env = some answer) (rest : Allows env point (next answer) trace) :
      Allows env point (.test guard next) trace

abbrev Accepts (env : Tape) (ok : Bool) (out : Slots) := Allows env (.returned ok out)

/-- Reduce just those source conditions decided by the path already taken
or by literal comparisons. -/
def Protocol.reduce (facts : Facts) : Protocol → Protocol
  | .test t k => match t.known facts with
    | some b => (k b).reduce facts
    | none => .test t k
  | other => other

theorem Allows.ofReduce (valid : Holds env facts) (h : Allows env point (plan.reduce facts) trace) :
    Allows env point plan trace := by
  induction plan with
  | free | enter | unsupported | again | returns | call => exact h
  | test t k ih =>
    cases known : t.known facts with
    | none => simpa [Protocol.reduce, known] using h
    | some b =>
      exact .test (Test.known_sound valid known) (ih b (by simpa [Protocol.reduce, known] using h))

end Vive.Compiler.Correspondence.Marked
