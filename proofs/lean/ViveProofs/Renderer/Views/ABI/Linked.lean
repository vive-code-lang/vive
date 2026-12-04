-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI
import ViveProofs.Renderer.Views.Packed.Host

/-! Interpret each byte worker with the macros selected by the supplied
    target configuration and physical header. Runtime.Active records the
    expansions of the literal and address forms used by nested calls.
    Packed.expansion identifies the conversion at each typed copy. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference
open C.Views (Heap)
open C.Views.Runtime (Environment Active active?)
open Renderer.Optimization (Completed)

def linked (product : C.Export) (env : Environment) (header : String) (macros : C.Scalar.Helpers)
    (fuel : Nat) (h : Caller) (heap : Heap) (control := true) : Result :=
  match active? env h.bigEndian header with
  | none => .undefined
  | some contents => run product env.clang header macros fuel h heap contents.host control

theorem host (product clang header macros fuel h heap profile) {control : Bool} :
    run product clang header macros fuel h heap profile control = run product clang header macros fuel h heap (control := control) := by
  simp only [run,call,invoke,C.Views.Program.launch,Packed.execute profile]

variable {req : Compiler.Rendered.Request} {source : Checked} {root header : String} {env : Environment}
variable {control : Bool} {h : Caller} {m : Memory} {reply : Reply} {heap : Heap}

theorem linked_eq (contents : Active env h.bigEndian header) (product macros fuel data) :
    linked product env header macros fuel h data control = run product env.clang header macros fuel h data (control := control) := by
  rw [linked,Packed.selected contents]
  exact host product env.clang header macros fuel h data contents.host

theorem linked_source_iff (a : Artifact req source root origin profile) (rt : C.Views.Runtime.Checked env.clang header)
    (contents : Active env h.bigEndian header) (macros : C.Scalar.Helpers)
    (ok : Supplied a.header.wrapper h m) (policy : RunPolicy) :
    (∃ fuel, linked a.product env header macros fuel h m.regions = .returned reply heap) ↔
    ∃ seen after, Completed source a.original policy (h.logical a.header.wrapper.outputs.length) m seen after ∧
      Effect a.header.wrapper h m seen after reply heap := by
  simp only [linked_eq contents]
  exact source_iff a rt macros ok policy

end ViveProofs.Renderer.Views.ABI
