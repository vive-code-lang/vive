-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Artifact
import ViveProofs.Renderer.Views.ABI

/-! Read the public wrapper from the export and run its real range
    tests before admitting any worker or provider. On return, stage
    and publish the private results using the common view ABI. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open C.Views.Foreign (Protocol)
open Core.Native.ViewC.Providers (contract semantics Covered)
open C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
open Compiler.Optimization (Outcome observed)
open Interleaving (Confined)
variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable {v : Protocol}
variable (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root action v)
variable {σ : Type} {svc : v.Service σ} {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ}

open C.Views (Admitted Heap Helpers)
open C.Views.Public (Wrapper)
open ABI (Supplied Caller Effect)
variable {hlp : Helpers} {fuel : Nat}

def publicResult (w : Wrapper) (h : Caller) : C.Views.Program.Next → ABI.Result
  | .undefined => .undefined
  | .stop ok out m => ABI.finish w h (.returned ok out m)
  | _ => .running

def run (v : Protocol) (product : C.Export) (svc : v.Service σ) (h : Caller) (heap : Heap) (initial : σ) (fuel : Nat)
    (lib : Helpers := .specified) (target := C.Views.Packed.portable) : ABI.Result × σ := Id.run do
  let ds := product.unit.definitions
  let some w := (C.Views.Public.lastDefinition ds).bind C.Views.Public.Parser.parse | return (.undefined,initial)
  unless C.Views.allowed h.addresses w.grouped w.tests lib do return (.returned (ABI.decline w) heap,initial)
  let some f := C.Views.Program.resolve ds w.target | return (.undefined,initial)
  unless f.worker.params.map C.Views.Variable.mode = w.modes do return (.undefined,initial)
  let (state,last) := v.drive ds svc w.target (h.actuals w.outputs.length) heap initial fuel target
  return (publicResult w h state,last)

theorem rejected (bad : ¬Admitted h.addresses (wrapper a).regions) (link : Helpers.Linked hlp) :
    run v a.product svc h heap st fuel hlp = (.returned (ABI.decline (wrapper a)) heap,st) := by
  have eq := a.header.checks.linked link h.addresses
  simp [run,a.header.last,a.header.parsed,eq,bad]
  rfl

theorem entered (good : Admitted h.addresses (wrapper a).regions) (link : Helpers.Linked hlp) :
    run v a.product svc h m.regions st fuel hlp =
      (publicResult (wrapper a) h (invocation a svc h m st fuel).1,(invocation a svc h m st fuel).2) := by
  have yes := (a.header.checks.linked link h.addresses).mpr good
  simp [run,a.header.last,a.header.parsed,yes,(image a).resolved,a.modes]
  rfl

theorem exposure (ok : Supplied (wrapper a) h m) (rep : Represents a status slots obs final) (area : Confines a h m final) :
    ∃ reply heap, publicResult (wrapper a) h (.stop status slots final.regions) = .returned reply heap ∧
      Effect (wrapper a) h m obs final reply heap := by
  obtain ⟨reply,heap,done,obs_⟩ := ABI.finished_of (ABI.signature a.shape) rep ok.admitted
    (fun ptr => (ok.destinations ptr).after area)
  exact ⟨reply,heap,done,area.weaken (fun _ _ => ABI.writes_of a.modes ok.args),obs_⟩

end ViveProofs.Renderer.Views.Providers
