-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Invoke

/-!
# Public return correspondence for every instruction budget

The typed parameters and destination object suffice to instantiate
the flow proof. Each admitted return agrees with a permitted Core
result, including the chosen NaN payload. The reference platform
discharges the complete mathematical primitive premise and gives
the exact Core result in both directions. The same exact result
holds for every host on a worker using only raw bit operations.
A forward graph returns within its number of instructions.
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
open Renderer.Floating (Requires canonical)
open Renderer.Floating.Group (issued_required issued_reference issued_bits issued_unique)

def Executed (p : Checked) (q : CheckedProc) (policy : RunPolicy) (mem : Memory) (fuel arity : Nat)
    (xs : List Datum) (v : Option Datum) :=
  ∃ out, Machine.exec p policy fuel (Machine.frame q (slots xs)) [] mem = .ok (.returned v.isSome out, mem) ∧
    Staged arity out v.isSome v

def Permitted (p : Checked) (q : CheckedProc) (policy : RunPolicy) (mem : Memory) (arity : Nat)
    (xs : List Datum) (v : Option Datum) :=
  ∃ out, Completion p policy Provider.closed (Machine.frame q (slots xs)) [] mem () (.returned v.isSome out) mem () ∧
    Staged arity out v.isSome v

theorem required (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (target : Renderer.Floating.Group.Requires c.image host) (fuel : Nat) :
    Behavior c policy mem Prediction.permitted xs dst caller fuel (run c ctrl host xs dst caller fuel) :=
  behavior admit ready valid (issued_required c.image (supplied c.signature valid) target fuel)

theorem reference (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs) (fuel : Nat) :
    Behavior c policy mem Prediction.reference xs dst caller fuel (run c ctrl canonical xs dst caller fuel) :=
  behavior admit ready valid (issued_reference c.image (supplied c.signature valid) fuel)

theorem raw (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (pure_ : c.image.primitives = []) (fuel : Nat) :
    Behavior c policy mem Prediction.reference xs dst caller fuel (run c ctrl host xs dst caller fuel) :=
  behavior admit ready valid (issued_bits c.image pure_ (supplied c.signature valid) fuel)

theorem allowed (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (target : Renderer.Floating.Group.Requires c.image host) (ran : run c ctrl host xs dst caller fuel = .returned ok store) :
    ∃ val, ok = val.isSome ∧ store = publish caller dst val ∧ Permitted p c.image.proc policy mem c.arity xs val := by
  have match_ := required (policy := policy) (mem := mem) admit ready valid target fuel
  rw [ran] at match_
  obtain ⟨val, out, held, pub, done⟩ := match_.permitted (oracle := Provider.closed) (host := ())
  cases held.status
  exact ⟨val, rfl, pub, out, done, held⟩

theorem of_exec (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (pair : Paired c.image policy mem host Prediction.reference (slots xs) fuel)
    (ran : Executed p c.image.proc policy mem fuel c.arity xs val) :
    run c ctrl host xs dst caller fuel = reports caller dst val := by
  obtain ⟨out, ret, staged⟩ := ran
  obtain ⟨pc, worker, produced, here, live⟩ := pair.of_return ret
  rw [equation valid, if_pos admit, produced]
  obtain ⟨v, st, out⟩ := forwarded ready here live
  rw [out, st.unique staged]

theorem exact_iff (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (pair : Paired c.image policy mem host Prediction.reference (slots xs) fuel) :
    run c ctrl host xs dst caller fuel = .returned ok store ↔
      ∃ val, ok = val.isSome ∧ store = publish caller dst val ∧ Executed p c.image.proc policy mem fuel c.arity xs val := by
  constructor
  · intro ret
    have match_ := behavior admit ready valid pair
    rw [ret] at match_
    obtain ⟨val, out, held, pub, done⟩ := match_.exact
    cases held.status
    exact ⟨val, rfl, pub, out, done, held⟩
  · rintro ⟨_, rfl, rfl, exec⟩
    exact of_exec admit ready valid pair exec

theorem terminates (admit : Admitted c ctrl) (ready : Ready c dst caller) (valid : Arguments c xs)
    (target : Renderer.Floating.Group.Requires c.image host) (forward : c.image.Forward) (enough : c.image.budget ≤ fuel) :
    ∃ val, run c ctrl host xs dst caller fuel = reports caller dst val ∧ Permitted p c.image.proc policy mem c.arity xs val := by
  have pair := issued_required (policy := policy) (m := mem) c.image (supplied c.signature valid) target fuel
  obtain ⟨ok, work, ran⟩ := pair.terminates forward enough
  obtain ⟨pc, out, here, shape, done, _⟩ := pair.of_native (oracle := Provider.closed) (state := ()) ran
  obtain ⟨val, held, sent⟩ := forwarded ready here shape
  rw [equation valid, if_pos admit, ran, sent]
  cases held.status
  exact ⟨val, rfl, out, done, held⟩

end ViveProofs.Exports.Floating
