-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Export.Runtime
import ViveProofs.Exports.Floating.Control.Eligible
import ViveProofs.Exports.Floating.Linked

/-!
# Public C execution from the observed thread controls

The wrapper, arithmetic helpers and admission gate are parsed
from the actual emitted unit and supplied runtime headers.
`runtime_iff` specifies the public status and caller store from
the observed register fields and original source interpretation
under the reference numerical implementation. A rejected control
mode preserves every caller object before the worker starts.
For a conforming numerical host `runtime_forward` gives the
bounded permitted result when controls admit the call.

The supplied registers describe the hardware reads. Their values
and the host implementation of its used IEEE arithmetic primitives
are separate parameters. Ordinary includes, the compiler and the
machine ABI supply the stated register and storage semantics.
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
open Vive.Compiler.RenderedFloating (SameParameters key)
open Vive.Compiler.Rendered (Path)
open Renderer.Optimization (Observation Completed)
open Vive.Compiler.Optimization (observed)
open Renderer.Floating (Requires canonical)

variable {c : Artifact source name product} {xs : List Datum}
open Native.FloatingC.Export (Runtime)
open Vive.C.Floating.Control (Registers)
open Vive.C.Floating.Header (Profile Host)
open Renderer.Floating.Header (Required)
open Control (Eligible control_iff)

variable {rt : Runtime c.call profile ieee envText}

abbrev Enabled (c : Artifact source name product) (profile : Profile) (regs : Registers) :=
  c.call.adapter.strict = false ∨ Eligible profile.target regs

def invoke (c : Artifact source name product) (rt : Runtime c.call profile ieee envText) (regs : Registers) (order : Bool)
    (host : Host) (xs : List Datum) (dst : Nat) (caller : Store) (k : Nat) :=
  run c.call (rt.gate.gate.test regs) (rt.arithmetic.worker.header.library.link order host) xs dst caller k

theorem enabled_iff : Admitted c.call (rt.gate.gate.test regs) ↔ Enabled c profile regs := by
  simp only [Enabled, Admitted, Vive.C.Floating.Adapter.permits, Bool.or_eq_true, Bool.not_eq_true', control_iff]

theorem disabled (off : ¬ Enabled c profile regs) :
    invoke c rt regs order platform xs dst caller k = .returned false caller :=
  refused (mt enabled_iff.mp off)

theorem runtime_iff (file : File files root request) (rt : Runtime file.artifact.call profile ieee envText)
    (legal : Legal file.artifact xs) (ready : Ready file.artifact.call dst caller) :
    (∃ k, invoke file.artifact rt regs order canonical xs dst caller k = .returned status out) ↔
      if Enabled file.artifact profile regs then ∃ v, Published caller dst v status out ∧ Meaning file policy mem xs v
      else status = false ∧ out = caller := by
  split
  · rename_i h
    exact linked_reference file rt.arithmetic legal (enabled_iff.mpr h) ready
  · rename_i off
    constructor
    · rintro ⟨_, run⟩
      rw [disabled off] at run
      exact Status.returned.inj run.symm
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, disabled off⟩

theorem runtime_forward (rt : Runtime c.call profile ieee envText) (legal : Legal c xs)
    (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Renderer.Floating.Group.Required rt.arithmetic.worker.header.library c.call.image platform)
    (forward : c.call.image.Forward) (enough : c.call.image.budget ≤ fuel) :
    if Enabled c profile regs then
      ∃ v, invoke c rt regs order platform xs dst caller fuel = reports caller dst v ∧
        Permitted source c.original policy mem c.call.arity xs v
    else invoke c rt regs order platform xs dst caller fuel = .returned false caller := by
  split
  · exact linked_forward rt.arithmetic legal (enabled_iff.mpr (by assumption)) ready stable target forward enough
  · exact disabled (by assumption)

end ViveProofs.Exports.Floating
