-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Bounds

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

structure Binding where
  slot : Nat
  value : Atom
  deriving Repr, DecidableEq

def Fits (env : Tape) (expected : List Binding) (slots : Slots) :=
  ∀ b ∈ expected, slots[b.slot]! = b.value.value env

def binds (regs : Registers) (expected : List Binding) : Bool :=
  expected.all fun b => decide (regs[b.slot]? = some b.value)

theorem Agrees.fits (h : Agrees env regs slots) (valid : binds regs bs) : Fits env bs slots := by
  intro b member
  have hit := of_decide_eq_true (List.all_eq_true.mp valid b member)
  rw [← h.value]
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hit]

inductive Protocol where
  | free
  | unsupported (reason : String)
  | again (values : List Binding)
  | returns (ok : Bool) (outputs : List Binding)
  | call (target : Target) (inputs : List Binding) (next : Bool → Protocol)
  | test (guard : Test) (next : Bool → Protocol)

inductive Allows (env : Tape) : Observation → Protocol → List Exchange → Prop where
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
  | free | unsupported | again | returns | call => exact h
  | test t k ih =>
    cases known : t.known facts with
    | none => simpa [Protocol.reduce, known] using h
    | some b =>
      exact .test (Test.known_sound valid known) (ih b (by simpa [Protocol.reduce, known] using h))

end Vive.Compiler.Correspondence.Marked
