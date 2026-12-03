-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Arguments
import ViveProofs.Exports.Floating.Publication

/-!
# Executing the two complete C definitions of a mixed export

`run` interprets the actual public wrapper text and the worker
definition it names. An unsuccessful thread-control admission
returns immediately with the original caller store. On admission
the wrapper passes each payload to the worker, waits for its
return, and publishes its result only on success.

`behavior` transports an entire worker prefix through that
adapter. On a return it provides the typed final objects and
the instruction trace ending at the same Core return. Both
normal and refusal outcomes identify the complete caller store.
-/

namespace ViveProofs.Exports.Floating

open Vive.Core Native Reference
open Vive.IEEE (Precision Raw)
open Native.FloatingC.Export (Public Signature parameters)
open Native.FloatingC.Workers (storage)
open Vive.C.Scalar (CType Store Status put)
open Vive.C.Floating (Worker Platform carrier)
open FrameOccupancy.Composition (Shaped layout Inputs)
open Renderer.Floating (representation initial fits_carrier)
open Renderer.Floating.Flow (Here observe Paired)
open Arithmetic.Floating (Prediction Completion)

variable {c : Public p root product} {caller : Store} {xs : List Datum} {dst : Nat}
open Renderer.Floating.Flow (Agreement Steps)

abbrev Admitted (c : Public p root product) (control : Bool) := c.adapter.permits control = true
abbrev Arguments (c : Public p root product) := Accepted c.image.proc.decl c.arity

def run (c : Public p root product) (control : Bool) (host : Platform) (xs : List Datum)
    (dst : Nat) (caller : Store) (fuel : Nat) :=
  Vive.C.Floating.runExport c.text c.image.definition.text control host (actuals xs) dst caller fuel

theorem equation (c : Public p root product) :
    run c ctrl platform xs dst caller fuel =
      if c.adapter.permits ctrl then c.adapter.call.finish dst caller (observe c.image platform (slots xs) fuel)
      else .returned false caller := by
  simp only [run, observe, Vive.C.Floating.runExport, Vive.C.Floating.runWorker, c.parsed, c.image.definition.parsed,
    Vive.C.Floating.Adapter.invoke, Vive.C.Scalar.Adapter.start, if_pos c.called, c.checks, Vive.C.Scalar.admitted, prepared]

theorem refused (h : ¬Admitted c ctrl) : run c ctrl platform xs dst caller fuel = .returned false caller := by
  rw [equation, if_neg h]

theorem preflight (h : c.adapter.strict) : run c false platform xs dst caller fuel = .returned false caller :=
  refused (by simp [Admitted, Vive.C.Floating.Adapter.permits, h])

inductive Behavior (c : Public p root product) (policy : RunPolicy) (m : Memory)
    (choose : Arithmetic.Floating.Sequence.Choose) (xs : List Datum) (dst : Nat) (caller : Store) (fuel : Nat) : Status → Prop where
  | running (path : Agreement c.image policy choose m 0 (entrySlots c.image.proc (slots xs)) fuel (.running out)) :
      Behavior c policy m choose xs dst caller fuel (.running out)
  | returned (bound : used < fuel)
      (steps : Steps c.image policy choose m used 0 (entrySlots c.image.proc (slots xs)) pc out)
      (last : c.image.proc.code[pc]? = some (.ret ok)) (here : Here c.image pc out staged)
      (result : Staged c.arity out ok val) :
      Behavior c policy m choose xs dst caller fuel (.returned ok (publish caller dst val))

theorem behavior (ok : Admitted c ctrl) (ready : Ready c dst caller)
    (pair : Paired c.image policy mem platform choose (slots xs) fuel) :
    Behavior c policy mem choose xs dst caller fuel (run c ctrl platform xs dst caller fuel) := by
  rw [equation, if_pos ok]
  unfold Paired at pair
  generalize observe c.image platform (slots xs) fuel = status at pair ⊢
  cases pair with
  | running steps here => exact .running (.running steps here)
  | returned bound steps last here =>
    obtain ⟨val, held, done⟩ := forwarded ready here (here.outputs last)
    rw [done, reports, held.status]
    exact .returned bound steps last here held

theorem Behavior.defined (h : Behavior c policy mem choose xs dst caller fuel outcome) : outcome ≠ .undefined := by
  cases h <;> simp

theorem Behavior.refusal (h : Behavior c policy mem choose xs dst caller fuel (.returned false store)) : store = caller := by
  cases h with
  | returned _ _ _ _ staged => cases staged; rfl

theorem Behavior.permitted (h : Behavior c policy mem choose xs dst caller fuel (.returned ok store)) :
    ∃ val out, Staged c.arity out ok val ∧ store = publish caller dst val ∧
      Completion p policy oracle (Machine.frame c.image.proc (slots xs)) [] mem host (.returned ok out) mem host := by
  cases h with
  | returned _ path site _ staged => exact ⟨_, _, staged, rfl, path.complete site⟩

theorem Behavior.exact (h : Behavior c policy mem Prediction.reference xs dst caller fuel (.returned ok store)) :
    ∃ val out, Staged c.arity out ok val ∧ store = publish caller dst val ∧
      Machine.exec p policy fuel (Machine.frame c.image.proc (slots xs)) [] mem = .ok (.returned ok out, mem) := by
  cases h with
  | returned bound path site _ staged =>
    exact ⟨_, _, staged, rfl, path.exact (fun _ _ h => h) site bound⟩

end ViveProofs.Exports.Floating
