-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Public
import ViveProofs.Renderer.Views.ABI.Linked
import ViveProofs.Exports.Hosted.Observation

/-! Link the range helpers, byte-copy order and macro environment to the
    parsed runtime header. The preflight precedes all provider interactions. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open Native.ScalarC.Hosted (Supplies catalog oracle)
open C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
open Compiler.Optimization (Outcome observed)
open Interleaving (Confined)
variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root action)
variable {σ : Type} {svc : Service σ} {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ}

open C.Views (Heap)
open C.Views.Runtime (Environment Active active?)
variable {env : Environment} {text : String}

theorem dispatch_eq (ds : List String) (target : C.ByteIO.Host) :
    C.Views.Provider.dispatchWith ds target = C.Views.Provider.dispatch ds := by
  funext state
  cases state <;> simp only [C.Views.Provider.dispatch,C.Views.Provider.dispatchWith,
    C.Views.Provider.effect,Packed.advance target,Packed.inside target,C.Views.Program.scan,Packed.step target]

theorem profile_eq (product svc_ h heap st fuel lib target) :
    run (σ := σ) product svc_ h heap st fuel lib target = run product svc_ h heap st fuel lib := by
  simp only [run,C.Views.Provider.run,dispatch_eq]

def linked (product : C.Export) (svc : Service σ) (h : ABI.Caller) (heap : Heap) (st : σ) (fuel : Nat)
    (env : Environment) (text : String) (macros : C.Scalar.Helpers) :=
  match C.Views.Runtime.Parser.library env.clang text, active? env h.bigEndian text with
  | some lib,some cfg => run product svc h heap st fuel (lib.link macros) cfg.host
  | _,_ => (.undefined,st)

variable (rt : C.Views.Runtime.Checked env.clang text) (compiled : Active env h.bigEndian text)
include rt compiled

theorem linked_eq (product : C.Export) :
    linked product svc h heap st fuel env text macros = run product svc h heap st fuel (rt.library.link macros) := by
  rw [linked,rt.parsed,Packed.selected compiled]
  exact profile_eq _ _ _ _ _ _ _ _

theorem linked_iff (ok : ABI.Supplied (wrapper a) h m) (host : Supplies (catalog src) (responses svc)) :
    (∃ n, linked a.product svc h m.regions st n env text macros = (.returned reply heap,last)) ↔
      Agrees a policy svc h m st reply heap last := by
  simp only [linked_eq rt compiled]
  exact source_iff a ok (Runtime.linked rt macros) host

theorem linked_rejected (bad : ¬C.Views.Admitted h.addresses (wrapper a).regions) :
    linked a.product svc h heap st fuel env text macros = (.returned (ABI.decline (wrapper a)) heap,st) := by
  rw [linked_eq rt compiled]
  exact rejected a bad (Runtime.linked rt macros)

end ViveProofs.Renderer.Views.Providers
