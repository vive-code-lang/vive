-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Source

/-!
# Linking public arithmetic to the selected IEEE runtime header

The header certificate comes from the supplied header text and
preprocessor profile. The binding checks the placement of both
the arithmetic worker and the guarded wrapper within its strict
scope. The permitted-result theorem requires the mathematical
rounding law only for the primitives used by the actual worker,
after resolving header aliases. The reference instance discharges
that law for all primitives and yields exact source equivalence.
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
open Native.FloatingC.Export (Binding)
open Renderer.Floating.Header (Required required_link linked_canonical)

theorem linked (binding : Binding c.call profile header) (h : Legal c xs)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Renderer.Floating.Group.Required binding.worker.header.library c.call.image platform)
    (ran : run c.call ctrl (binding.worker.header.library.link order platform) xs dst caller fuel = .returned status store) :
    ∃ v, Published caller dst v status store ∧ Permitted source c.original policy mem c.call.arity xs v :=
  permitted_result h admit ready stable (Renderer.Floating.Group.linked binding.worker.header.valid target order) ran

theorem reference_required (lib : Vive.C.Floating.Header.Library) (worker : Worker) :
    Required lib worker canonical :=
  fun p call _ => Arithmetic.Floating.Root.allows (Renderer.Floating.reference_implements p call)

theorem group_reference_required (lib : Vive.C.Floating.Header.Library) (img : Native.FloatingC.Group.Image p n sym unit) :
    Renderer.Floating.Group.Required lib img canonical := fun f _ => reference_required lib f.worker

theorem linked_reference (file : File files root request) (binding : Binding file.artifact.call profile header)
    (h : Legal file.artifact xs) (admit : Admitted file.artifact.call ctrl) (ready : Ready file.artifact.call dst caller) :
    (∃ fuel, run file.artifact.call ctrl (binding.worker.header.library.link order canonical) xs dst caller fuel =
      .returned status out) ↔ ∃ v, Published caller dst v status out ∧ Meaning file policy mem xs v := by
  rw [linked_canonical binding.worker.header.valid]
  exact source_iff file h admit ready

theorem linked_forward (bound : Binding c.call profile header) (h : Legal c xs)
    (admit : Admitted c.call ctrl) (ready : Ready c.call dst caller) (stable : c.stable)
    (target : Renderer.Floating.Group.Required bound.worker.header.library c.call.image platform)
    (forward : c.call.image.Forward) (enough : c.call.image.budget ≤ fuel) :
    ∃ v, run c.call ctrl (bound.worker.header.library.link order platform) xs dst caller fuel = reports caller dst v ∧
      Permitted source c.original policy mem c.call.arity xs v :=
  forward_result h admit ready stable (Renderer.Floating.Group.linked bound.worker.header.valid target order) forward enough

end ViveProofs.Exports.Floating
