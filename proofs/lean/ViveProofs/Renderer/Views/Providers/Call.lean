-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Artifact
import ViveProofs.Renderer.Views.ABI

/-! Read the public wrapper from the export and run its real range
    tests before admitting any worker or provider. On return, stage
    and publish the private results using the common view ABI. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open C.Views.Foreign (Protocol)
open Core.Native.ViewC.Providers (Connection Covered)
open C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
open Compiler.Optimization (Outcome observed)
open Interleaving (Confined)
variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable {v : Protocol}
variable (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root action v)
variable {σ : Type} {logic : Provider.Oracle σ} {host : v.Host σ} {svc : v.Service σ} {control : Bool} {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ} {result : ABI.Result}

open C.Views (Admitted Heap Helpers)
open C.Views.Public (Wrapper)
open ABI (Supplied Caller Effect)
variable {hlp : Helpers} {fuel : Nat}

def publicResult (w : Wrapper) (h : Caller) : C.Views.Program.Next → ABI.Result
  | .undefined => .undefined
  | .stop ok out m => ABI.finish w h (.returned ok out m)
  | _ => .running

def prepare (product : C.Export) (h : Caller) (heap : Heap) (lib : Helpers) (control := true) : Sum ABI.Result Wrapper := Id.run do
  let ds := product.unit.definitions
  let some w := (C.Views.Public.lastDefinition ds).bind C.Views.Public.Parser.parse | return .inl .undefined
  unless w.permits control && h.inBounds w.bounds && C.Views.allowed h.addresses w.grouped w.tests lib do return .inl (.returned (ABI.decline w) heap)
  let some f := C.Views.Program.resolve ds w.target | return .inl .undefined
  unless f.worker.params.map C.Views.Variable.mode = w.modes do return .inl .undefined
  return .inr w

def run (v : Protocol) (product : C.Export) (svc : v.Service σ) (h : Caller) (heap : Heap) (initial : σ) (fuel : Nat)
    (lib : Helpers := .specified) (target := C.Views.Packed.portable) (control := true) : ABI.Result × σ :=
  match prepare product h heap lib control with
  | .inl result => (result,initial)
  | .inr w =>
    let (state,last) := v.drive product.unit.definitions svc w.target (h.actuals w.outputs.length) heap initial fuel target
    (publicResult w h state,last)

/-- The finite prefixes of the public invocation, including both complete
    returns and suspensions. Each external reply may have multiple outcomes. -/
def Visit (v : Protocol) (product : C.Export) (host : v.Host σ) (h : Caller) (heap : Heap) (initial : σ)
    (lib : Helpers) (result : ABI.Result) (last : σ) (target := C.Views.Packed.portable) (control := true) : Prop :=
  let ds := product.unit.definitions
  match prepare product h heap lib control with
  | .inl ret => ret = result ∧ initial = last
  | .inr w =>
    ∃ next, C.Scalar.Foreign.Trace (v.move ds target) host (C.Views.Provider.start ds w.target (h.actuals w.outputs.length) heap)
      initial next last ∧ publicResult w h next = result

theorem visit_iff (product : C.Export) :
    Visit v product (responses svc) h heap st lib result last target control ↔
      ∃ n, run v product svc h heap st n lib target control = (result,last) := by
  unfold Visit run
  cases prepare product h heap lib control with
  | inl ret => simp
  | inr w =>
    constructor
    · rintro ⟨next,trace,rfl⟩
      obtain ⟨n,got⟩ := Hosted.drive_of_trace trace
      exact ⟨n,by simp only [Protocol.drive,got]⟩
    · rintro ⟨n,ran⟩
      dsimp only at ran
      cases hit : v.drive product.unit.definitions svc w.target (h.actuals w.outputs.length) heap st n target with
      | mk next last_ =>
        rw [hit] at ran
        obtain ⟨e,rfl⟩ := Prod.mk.inj ran
        exact ⟨_,Hosted.trace_of_drive hit,e⟩

theorem reject (bad : ¬Admitted h.addresses (wrapper a).regions) (link : Helpers.Linked hlp) :
    prepare a.product h heap hlp = .inl (.returned (ABI.decline (wrapper a)) heap) := by
  have eq := a.header.checks.linked link h.addresses
  simp [prepare,a.header.last,a.header.parsed,eq,bad]
  rfl

theorem ready (good : Supplied (wrapper a) h m) (link : Helpers.Linked hlp) :
    prepare a.product h heap hlp = .inr (wrapper a) := by
  have yes := (a.header.checks.linked link h.addresses).mpr good.admitted
  simp [prepare,a.header.last,a.header.parsed,yes,good.bounds,(image a).resolved,a.modes]
  rfl

theorem rejected (bad : ¬Admitted h.addresses (wrapper a).regions) (link : Helpers.Linked hlp) :
    run v a.product svc h heap st fuel hlp = (.returned (ABI.decline (wrapper a)) heap,st) := by
  rw [run,reject a bad link]

theorem entered (good : Supplied (wrapper a) h m) (link : Helpers.Linked hlp) :
    Visit v a.product host h m.regions st hlp out last ↔
      ∃ next, History a host h m st next last ∧ publicResult (wrapper a) h next = out := by
  simp only [Visit,ready a good link]

theorem exposure (ok : Supplied (wrapper a) h m) (rep : Represents a status slots obs final) (area : Confines a h m final) :
    ∃ reply heap, publicResult (wrapper a) h (.stop status slots final.regions) = .returned reply heap ∧
      Effect (wrapper a) h m obs final reply heap := by
  obtain ⟨reply,heap,done,obs_⟩ := ABI.finished_of (ABI.signature a.shape) a.errors rep ok.admitted
    (fun ptr => (ok.destinations ptr).after area)
  exact ⟨reply,heap,done,area.weaken (fun _ _ => ABI.writes_of a.modes ok.args),obs_⟩

end ViveProofs.Renderer.Views.Providers
