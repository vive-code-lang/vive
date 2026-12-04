-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Public
import ViveProofs.Renderer.Views.ABI.Linked
import ViveProofs.Exports.Hosted.Observation

/-! Link the range helpers, byte-copy order and macro environment to the
    parsed runtime header. The preflight precedes all provider interactions. -/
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

open C.Views (Heap)
open C.Views.Runtime (Environment Active active?)
variable {env : Environment} {text : String}

theorem dispatch_eq (v : Protocol) (ds : List String) (target : C.ByteIO.Host) :
    v.move ds target = v.move ds := by
  funext state
  cases state <;> cases v <;> simp only [Protocol.move,Protocol.offer,C.Views.Provider.dispatchFor,
    C.Views.Ambient.effect,C.Views.Foreign.effect,C.Views.Provider.effect,Packed.advance target,Packed.inside target,C.Views.Program.scan,Packed.step target]

theorem profile_eq (v : Protocol) (product svc_ h heap st fuel lib target) :
    run (σ := σ) v product svc_ h heap st fuel lib target control = run v product svc_ h heap st fuel lib (control := control) := by
  simp only [run,Protocol.drive,dispatch_eq]

def linked (v : Protocol) (product : C.Export) (svc : v.Service σ) (h : ABI.Caller) (heap : Heap) (st : σ) (fuel : Nat)
    (env : Environment) (text : String) (macros : C.Scalar.Helpers) (control := true) :=
  match C.Views.Runtime.Parser.library env.clang text, active? env h.bigEndian text with
  | some lib,some cfg => run v product svc h heap st fuel (lib.link macros) cfg.host control
  | _,_ => (.undefined,st)

def LinkedHistory (v : Protocol) (product : C.Export) (host : v.Host σ) (h : ABI.Caller) (heap : Heap) (st : σ)
    (env : Environment) (text : String) (macros : C.Scalar.Helpers) (result : ABI.Result) (last : σ) (control := true) : Prop :=
  match C.Views.Runtime.Parser.library env.clang text, active? env h.bigEndian text with
  | some lib,some cfg => Visit v product host h heap st (lib.link macros) result last cfg.host control
  | _,_ => result = .undefined ∧ last = st

variable (rt : C.Views.Runtime.Checked env.clang text) (compiled : Active env h.bigEndian text)
include rt compiled

theorem linked_eq (product : C.Export) :
    linked v product svc h heap st fuel env text macros control =
      run v product svc h heap st fuel (rt.library.link macros) (control := control) := by
  rw [linked,rt.parsed,Packed.selected compiled]
  exact profile_eq v _ _ _ _ _ _ _ _

theorem linked_history_eq (product : C.Export) :
    LinkedHistory v product host h heap st env text macros result last control ↔
      Visit v product host h heap st (rt.library.link macros) result last (control := control) := by
  rw [LinkedHistory,rt.parsed,Packed.selected compiled]
  simp only [Visit,dispatch_eq]

theorem linked_history (ok : ABI.Supplied (wrapper a) h m) (sup : Connection src v logic host) :
    LinkedHistory v a.product host h m.regions st env text macros (.returned reply heap) last ↔
      Agrees a policy logic h m st reply heap last := by
  rw [linked_history_eq rt compiled]
  exact history_iff a ok (Runtime.linked rt macros) sup

theorem linked_history_rejected (bad : ¬C.Views.Admitted h.addresses (wrapper a).regions) :
    LinkedHistory v a.product host h heap st env text macros result last ↔
      result = .returned (ABI.decline (wrapper a)) heap ∧ last = st := by
  rw [linked_history_eq rt compiled,Visit,reject a bad (Runtime.linked rt macros)]
  simp only [eq_comm]

theorem linked_iff (ok : ABI.Supplied (wrapper a) h m) (host : Connection src v logic (responses svc)) :
    (∃ n, linked v a.product svc h m.regions st n env text macros = (.returned reply heap,last)) ↔
      Agrees a policy logic h m st reply heap last := by
  simp only [linked_eq rt compiled]
  exact source_iff a ok (Runtime.linked rt macros) host

theorem linked_rejected (bad : ¬C.Views.Admitted h.addresses (wrapper a).regions) :
    linked v a.product svc h heap st fuel env text macros = (.returned (ABI.decline (wrapper a)) heap,st) := by
  rw [linked_eq rt compiled]
  exact rejected a bad (Runtime.linked rt macros)

end ViveProofs.Renderer.Views.Providers
