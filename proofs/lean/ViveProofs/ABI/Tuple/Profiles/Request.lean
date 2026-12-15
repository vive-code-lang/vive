-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Profiles
import ViveProofs.ABI.Tuple.Profiles.Control
import ViveProofs.ABI.Tuple.Profiles.Comparison
import ViveProofs.ABI.Tuple.Observation
import ViveProofs.Exports.Target

/-! The public profile selected by the actual preprocessor. The
    call reads the last definition, resolves its target by name
    and follows physical labels in one shared C store. -/
namespace ViveProofs.ABI.Tuple.Profiles
open Vive.C.Scalar
open Vive.C.Scalar.Preprocessor (Macros speed)
open Vive.Compiler.ValueABI (Words)
open Vive.Compiler.ValueABI.Rendered (Profiled Schema)
variable {sig : Schema} {w : Words}

def run (macros : Macros) (action : Vive.Core.Result Vive.C.Export) (values : List Int)
    (dst : Destinations) (caller : Store) : Invocation :=
  match Exports.Target.product macros action with
  | none => fun _ => .undefined
  | some product => tupleCall product.unit.definitions values dst caller

variable (c : Profiled sig graph root style action mode) (macros : Macros)

abbrev call (_c : Profiled sig graph root style action mode) (macros : Macros) (w : Words) :=
  run macros action (args w sig.arity)

theorem agrees : Agreement (call c macros w dst caller) (Tuple.run c.cold.call w dst caller) := by
  have low : Tuple.run c.cold.call w dst caller = fun n =>
      c.cold.call.public_.adapter.invoke c.cold.call.body.image.definition.worker (args w sig.arity)
        dst caller n c.cold.call.product.unit.definitions := by
    funext n
    simp only [Tuple.run,runTuple,c.cold.call.public_.parsed,c.cold.call.body.image.definition.parsed]
  rw [low]
  unfold call run
  cases pick : speed macros
  · rw [Exports.Target.produced pick c.cold.call.emitted]
    exact physical c.cold.call.last c.cold.call.public_.parsed c.cold.call.body.image.resolved c.cold.call.body.called
  · rw [Exports.Target.produced pick c.other.produced]
    have invokes := valid c.other.units c.other.found c.cold.call.body.image.resolved c.cold.call.body.called
    exact (physical c.other.same c.cold.call.public_.parsed c.other.found invokes).trans
      (comparison c.other.units c.other.found c.cold.call.body.image.resolved c.cold.call.body.called (Shape.arity c.cold.call.public_.shape))

theorem returns :
    (∃ n, call c macros w dst caller n = .returned ok fields store) ↔
      ∃ k, Tuple.run c.cold.call w dst caller k = .returned ok fields store :=
  (agrees c macros).returns

variable (ranges : DestinationsOK c.cold.call.public_.adapter dst)
  (objects : Objects c.cold.call.public_.adapter dst caller)
include ranges objects

theorem defined : call c macros w dst caller n ≠ .undefined := by
  apply (agrees c macros).safe
  intro k
  obtain ⟨_,_,_,safe⟩ := direct_within (policy := {}) (m := {}) (w := w) c.cold.call objects ranges k
  exact safe.defined

end ViveProofs.ABI.Tuple.Profiles
