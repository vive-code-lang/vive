-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Preflight
import ViveProofs.Exports.Floating.Publication

/-!
# Executing the complete C definitions of a mixed export

`run` interprets the actual public wrapper text and resolves every
invoked worker from the emitted unit. An unsuccessful thread-control admission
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
open Renderer.Floating.Group (AtRoot observe Paired)
open Arithmetic.Floating (Prediction Completion)

variable {c : Public p root product} {caller : Store} {xs : List Datum} {dst : Nat}
open Renderer.Floating.Group (Prefix Steps)

abbrev Admitted (c : Public p root product) (control : Bool) := c.adapter.permits control = true
abbrev Arguments (c : Public p root product) := Accepted c.image.proc.decl c.arity

def run (c : Public p root product) (control : Bool) (host : Platform) (xs : List Datum)
    (dst : Nat) (caller : Store) (fuel : Nat) :=
  Vive.C.Floating.Program.export_ product.unit.definitions c.text control host (actuals c.adapter.call.inputs xs) dst caller fuel

theorem equation (valid : Arguments c xs) :
    run c ctrl platform xs dst caller fuel =
      if c.adapter.permits ctrl then c.adapter.finish dst caller (observe c.image platform (slots xs) fuel)
      else .returned false caller := by
  simp only [run, observe, Vive.C.Floating.Program.export_, c.parsed, c.image.resolved,
    Vive.C.Floating.Program.invoke, Vive.C.Scalar.Adapter.start, if_pos c.called, range_pass valid, prepared c valid]

theorem outside (h : Payloads (parameters c.image.proc.decl c.arity) xs)
    (bad : within (parameters c.image.proc.decl c.arity) xs = false) :
    run c ctrl platform xs dst caller fuel = .returned false caller := by
  simp only [run,Vive.C.Floating.Program.export_,c.parsed,c.image.resolved,Vive.C.Floating.Program.invoke,
    Vive.C.Scalar.Adapter.start,if_pos c.called,range_test h,bad,ite_self]

theorem refused (h : ¬Admitted c ctrl) : run c ctrl platform xs dst caller fuel = .returned false caller := by
  simp only [run,Vive.C.Floating.Program.export_,c.parsed,Vive.C.Floating.Program.invoke,if_neg h]

theorem preflight (h : c.adapter.strict) : run c false platform xs dst caller fuel = .returned false caller :=
  refused (by simp [Admitted, Vive.C.Floating.Adapter.permits, h])

inductive Behavior (c : Public p root product) (policy : RunPolicy) (m : Memory)
    (choose : Arithmetic.Floating.Sequence.Choose) (xs : List Datum) (dst : Nat) (caller : Store) (fuel : Nat) : Status → Prop where
  | running (path : Prefix c.image policy choose m (slots xs) fuel (.running out)) :
      Behavior c policy m choose xs dst caller fuel (.running out)
  | returned (bound : used < fuel)
      (steps : Steps c.image policy choose m used (slots xs) pc out)
      (last : c.image.proc.code[pc]? = some (.ret ok)) (here : AtRoot c.image pc out staged)
      (result : Staged c.arity out ok val) :
      Behavior c policy m choose xs dst caller fuel (.returned ok (publish caller dst val))

theorem behavior (ok : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (pair : Paired c.image policy mem platform choose (slots xs) fuel) :
    Behavior c policy mem choose xs dst caller fuel (run c ctrl platform xs dst caller fuel) := by
  rw [equation valid, if_pos ok]
  unfold Paired at pair
  generalize observe c.image platform (slots xs) fuel = status at pair ⊢
  cases pair with
  | running steps here bound => exact .running (.running steps here bound)
  | returned bound steps last here =>
    obtain ⟨val, held, done⟩ := forwarded ready here (here.outputs last)
    rw [done, reports, held.status]
    exact .returned bound steps last here held

theorem Behavior.defined (h : Behavior c policy mem choose xs dst caller fuel outcome) : outcome ≠ .undefined := by
  cases h <;> simp

theorem Behavior.refusal (h : Behavior c policy mem choose xs dst caller fuel (.returned false store)) : store = caller := by
  cases h with
  | returned _ _ _ _ staged => cases staged; rfl

theorem Behavior.boolean (h : Behavior c policy mem choose xs dst caller fuel (.returned true store))
    (ready : Ready c dst caller) (flag : c.adapter.call.result = .boolean) :
    ∃ b : Bool, store dst = some ⟨.u64, some (if b then 1 else 0), true⟩ := by
  cases h with
  | returned _ _ _ here staged =>
    cases staged with
    | value x slot => exact boolean_destination ready flag here x slot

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
