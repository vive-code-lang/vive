-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Linked
import ViveProofs.Renderer.Views.ABI.Control

/-! IEEE admission before the call to a stateful worker. Rejection
    publishes the type-appropriate refusal and preserves the host
    state and every caller object. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open C.Floating.Control (Certificate Registers)
open C.Views.Runtime (Active Environment)
open C.Views.Foreign (Protocol)
open Native.ViewC.Providers (Connection)
open ABI (Eligible permits_iff)

variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable {v : Protocol} (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root action v)
variable {h : ABI.Caller} {env : Environment} {text : String}
variable {σ : Type} {logic : Provider.Oracle σ} {host : v.Host σ} {st last : σ} {result : ABI.Result}
variable {ieee control : String} {arch : C.Floating.Header.Profile}
variable (rt : C.Views.Runtime.Checked env.clang text) (cfg : Active env h.bigEndian text)
  (cert : Certificate arch ieee control) (r : Registers)

theorem preflight :
    prepare a.product h heap lib (cert.gate.test r) =
      if Eligible (wrapper a) arch.target r then prepare a.product h heap lib
      else .inl (.returned (ABI.decline (wrapper a)) heap) := by
  by_cases ok : Eligible (wrapper a) arch.target r <;>
    simp [prepare,a.header.last,a.header.parsed,permits_iff,ok]
  rfl

include rt cfg in
theorem linked_control :
    LinkedHistory v a.product host h heap st env text macros result last (cert.gate.test r) ↔
      if Eligible (wrapper a) arch.target r then LinkedHistory v a.product host h heap st env text macros result last
      else result = .returned (ABI.decline (wrapper a)) heap ∧ last = st := by
  simp only [linked_history_eq rt cfg,Visit,preflight a cert]
  by_cases ok : Eligible (wrapper a) arch.target r <;> simp [ok,eq_comm]

include rt cfg in
theorem controlled_history (ok : ABI.Supplied (wrapper a) h m) (sup : Connection src v logic host) :
    LinkedHistory v a.product host h m.regions st env text macros (.returned reply heap) last (cert.gate.test r) ↔
      if Eligible (wrapper a) arch.target r then Agrees a policy logic h m st reply heap last
      else reply = ABI.decline (wrapper a) ∧ heap = m.regions ∧ last = st := by
  rw [linked_control a rt cfg cert]
  split
  · exact linked_history a rt cfg ok sup
  · simp [and_assoc]

end ViveProofs.Renderer.Views.Providers
