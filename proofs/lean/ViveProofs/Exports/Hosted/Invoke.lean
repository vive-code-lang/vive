-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.HostedExport
import ViveProofs.Exports.Call
import ViveProofs.Renderer.Shared.External.Wrapper

/-! Reconstruct the initial state of a public C call from the
    definitions in its unit. A worker return publishes the promised
    value while preserving the final state of the foreign service. -/
namespace ViveProofs.Exports.Hosted
open Vive.Core Reference Native.ScalarC.Hosted
open Vive.C.Scalar
open Renderer.Groups (Related)
open Renderer.Hosted (Published)
open Vive.Compiler.Rendered.Hosted (Artifact)
open Vive.C.Scalar.Foreign (Service responses)
variable {service : Service σ} {start final : σ} {p : Checked} {root : String}
variable (c : Artifact p root emission)

abbrev group := c.call.image.certificate.image
abbrev worker := c.call.image.definition.worker
abbrev proc := c.call.image.proc
abbrev entry (xs : List Int) := Program.start c.product.unit.definitions c.call.adapter.target ((worker c).storage xs)
abbrev invoke (service : Service σ) (xs : List Int) (n : Nat) (st : σ) :=
  Vive.C.Scalar.Foreign.run c.product.unit.definitions service n (entry c xs,st)
abbrev run (service : Service σ) := Vive.C.Scalar.Shared.External.runExport c.product service

theorem isolated (service : Service σ) : run c service xs dst caller n start =
    Vive.C.Scalar.Foreign.runExport c.product service xs dst caller n start := by
  rw [run,Renderer.Shared.External.export_eq]

theorem resolves : Worker.resolve c.product.unit.definitions c.call.adapter.target = some (worker c) :=
  (Renderer.Groups.root_resolved (group c)).trans (congrArg some c.call.image.certificate.worker)

theorem initial (bound : Carriers c.call.inputs xs) :
    Related (group c) policy m (.next (Machine.frame (proc c) (Exports.arguments c.call.inputs xs)) [] m) (entry c xs) := by
  have typed := c.call.image.certificate.typed
  have src := c.call.image.certificate.proc
  have dst := c.call.image.certificate.worker
  have ready : Renderer.Workers.Initialized (group c).root.proc (entrySlots (proc c) (Exports.arguments c.call.inputs xs)) := by
    rw [src]
    exact initialized c.call bound
  have align : Renderer.Groups.Stored (group c).root ((worker c).storage xs) (entrySlots (proc c) (Exports.arguments c.call.inputs xs)) := by
    unfold Renderer.Groups.Stored
    rw [dst]
    exact entered c.call bound
  have hit := Renderer.Groups.initial_frame (m := m) (policy := policy) (group c) typed ready align
  rw [src] at hit
  exact hit

theorem refuses_input (bound : Carriers c.call.inputs xs) (bad : valid c.call.inputs xs = false) :
    run c service xs dst caller n start = (.returned false caller,start) := by
  simp [isolated,Vive.C.Scalar.Foreign.runExport,c.call.last,c.call.parsed,resolves,Adapter.start,
    if_pos c.call.called,preflight_correct c.call bound,bad]

theorem accepts_input (bound : Carriers c.call.inputs xs) (good : valid c.call.inputs xs) :
    run c service xs dst caller n start =
      (c.call.adapter.finish dst caller (invoke c service xs n start).1.view,(invoke c service xs n start).2) := by
  simp [isolated,Vive.C.Scalar.Foreign.runExport,c.call.last,c.call.parsed,resolves,Adapter.start,
    if_pos c.call.called,preflight_correct c.call bound,good,invoke,entry,Program.start]

theorem finish (dstReady : Writable c.call.adapter.result dst caller) (pub : Published (group c) ok slots work) :
    ∃ store, c.call.adapter.finish dst caller (.returned ok work) = .returned ok store ∧
      Publication c.call.adapter.result c.call.inputs.length dst caller slots ok store := by
  cases ok with
  | false => exact ⟨caller,rfl,.refused⟩
  | true =>
    obtain ⟨memory,occupied⟩ := pub
    unfold Renderer.Groups.Stored at memory
    rw [c.call.image.certificate.worker] at memory
    rw [c.call.image.certificate.proc] at occupied
    obtain ⟨out,h,pub⟩ := publishes c.call occupied memory dstReady
    exact ⟨out,by simp only [Adapter.finish,h],pub⟩

theorem from_worker (host : Supplies (catalog p) (responses service)) (bound : Carriers c.call.inputs xs)
    (returned : invoke c service xs n start = (.returned ok work,final)) (m : Memory) (policy : RunPolicy) :
    ∃ slots, Renderer.Hosted.Source c.target policy (catalog p) (responses service)
      (Machine.frame (proc c) (Exports.arguments c.call.inputs xs)) [] m start (.returned ok slots) m final ∧
      Published (group c) ok slots work :=
  Renderer.Hosted.reflected c.call.image.certificate.typed host (Renderer.Hosted.run_of_replay returned) (initial c bound)

/-- Every prefix of the emitted C call avoids an undefined operation. -/
theorem defined (host : Supplies (catalog p) (responses service)) (bound : Carriers c.call.inputs xs)
    (dstReady : Writable c.call.adapter.result dst caller) (n : Nat) (start : σ) :
    (run c service xs dst caller n start).1 ≠ .undefined := by
  cases valid_ : valid c.call.inputs xs
  · rw [refuses_input c bound valid_]; simp
  rw [accepts_input c bound valid_]
  cases next : invoke c service xs n start with
  | mk result final =>
    cases result with
    | undefined =>
      have safe := Renderer.Hosted.prefix_safe c.call.image.certificate.typed host (Renderer.Hosted.replay_prefix next)
        (initial (m := {}) (policy := {}) c bound)
      exact (safe rfl).elim
    | running => simp [Adapter.finish,Program.State.view]
    | returned =>
      obtain ⟨_,_,pub⟩ := from_worker c host bound next {} {}
      obtain ⟨_,hit,_⟩ := finish c dstReady pub
      simp [Program.State.view,hit]

end ViveProofs.Exports.Hosted
