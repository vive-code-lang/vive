-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Carried
import ViveProofs.Exports.Floating.Runtime
import ViveProofs.Arithmetic.Conversion.Permitted.Walk

/-!
# Numerical postconditions for permitted public results

Every completed source formula constrains its returned bits by
the nested arithmetic relation. The public worker refinement
transports this result to the caller's pointer. The bounded law
includes the runtime header and the actual control-register test,
with an immediate refusal preserving the caller's store when
the thread fails admission.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Vive.Compiler.Correspondence.Conversion (Verified inputs FloatTerm Tree Schema)
open Arithmetic.Conversion.Permitted (Allows Outcome)
open Arithmetic.Floating (Calculates Root)
open Native.FloatingC.Export (Runtime)
open Renderer.Floating.Group (Required)
variable {c : Artifact source name product} {n : Nat} {schema : Schema n}

theorem result (form : Verified p q schema) (valid : FrameOccupancy.Composition.Inputs p.records q.decl (slots xs))
    (ran : Permitted p q policy mem n xs answer) : Expected schema xs answer :=
  (result_iff form valid).mp ran

theorem permitted_formula_iff (form : Verified source c.original schema) (valid : Legal c xs) :
    Permitted source c.original policy mem c.call.arity xs answer ↔ Expected schema xs answer := by
  rw [arity form]
  exact result_iff form valid.source

theorem formula_permitted (form : Verified source c.original schema) (valid : Legal c xs)
    (ran : Permitted source c.original policy mem c.call.arity xs answer) : Expected schema xs answer :=
  (permitted_formula_iff form valid).mp ran

theorem public_formula (form : Verified source c.original schema) (valid : Legal c xs)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Renderer.Floating.Group.Requires c.call.image platform)
    (done : run c.call ctrl platform xs dst caller fuel = .returned ok out) :
    ∃ v, Published caller dst v ok out ∧ Expected schema xs v := by
  obtain ⟨v, out, h⟩ := permitted_result (policy := {}) (mem := {}) valid admit ready stable target done
  exact ⟨v, out, formula_permitted form valid h⟩

theorem runtime_formula (form : Verified source c.original schema) (rt : Runtime c.call profile ieee envText)
    (valid : Legal c xs) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Required rt.arithmetic.worker.header.library c.call.image platform)
    (forward : c.call.image.Forward) (enough : c.call.image.budget ≤ fuel) :
    if Enabled c profile regs then
      ∃ v, Expected schema xs v ∧ invoke c rt regs order platform xs dst caller fuel = reports caller dst v
    else invoke c rt regs order platform xs dst caller fuel = .returned false caller := by
  have run := runtime_forward (policy := {}) (mem := {}) (regs := regs) (order := order) rt valid ready stable target forward enough
  split
  · rw [if_pos (by assumption)] at run
    obtain ⟨v, done, ran⟩ := run
    exact ⟨v,formula_permitted form valid ran,done⟩
  · exact disabled (by assumption)

theorem payload {answer : Option Datum} {x : Datum} (field : answer.map Datum.value = some x.value) :
    answer = some x := by
  obtain ⟨y, eq, value⟩ := Option.map_eq_some.mp field
  rwa [Datum.value_inj y x value] at eq

end ViveProofs.Exports.Floating
