-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Linked
import ViveProofs.Exports.Floating.Control.Eligible

/-! Connect the first condition of an IEEE byte-view entry to the
    runtime's architecture-specific control-register test. Only an
    admitted thread reaches the range checks and worker. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Core Reference
open C.Floating.Control (Certificate Registers Target)
open C.Views.Public (Wrapper)
open C.Views.Runtime (Active Environment)
open Renderer.Optimization (Completed)

abbrev Eligible (w : Wrapper) (target : Target) (regs : Registers) :=
  w.strict = false ∨ Exports.Floating.Control.Eligible target regs

variable {req : Compiler.Rendered.Request} {source : Checked} {root header : String} {env : Environment}
variable {h : Caller} {m : Memory}
variable (a : Artifact req source root output profile)
variable {ieee control : String} {arch : C.Floating.Header.Profile}
variable (rt : C.Views.Runtime.Checked env.clang header) (cfg : Active env h.bigEndian header)
  (cert : Certificate arch ieee control) (r : Registers)

theorem permits_iff (cert : Certificate arch ieee control) (r : Registers) (w : Wrapper) :
    w.permits (cert.gate.test r) ↔ Eligible w arch.target r := by
  simp [Eligible,Wrapper.permits,Exports.Floating.Control.control_iff,or_comm]

include rt cfg in
theorem linked_control :
    linked a.product env header macros fuel h heap (cert.gate.test r) =
      if Eligible a.header.wrapper arch.target r then linked a.product env header macros fuel h heap
      else .returned (decline a.header.wrapper) heap := by
  simp only [linked_eq cfg,run,a.header.last,a.header.parsed,rt.parsed,Option.some_bind]
  by_cases ok : Eligible a.header.wrapper arch.target r <;> simp [call,permits_iff,ok]

include rt cfg in
theorem controlled_source_iff (ok : Supplied a.header.wrapper h m) (policy : RunPolicy) :
    (∃ n, linked a.product env header macros n h m.regions (cert.gate.test r) = .returned reply heap) ↔
      if Eligible a.header.wrapper arch.target r then
        ∃ seen after, Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m seen after ∧
          Effect a.header.wrapper h m seen after reply heap
      else reply = decline a.header.wrapper ∧ heap = m.regions := by
  simp only [linked_control a rt cfg cert]
  split
  · exact linked_source_iff a rt cfg macros ok policy
  · simp [eq_comm]

end ViveProofs.Renderer.Views.ABI
