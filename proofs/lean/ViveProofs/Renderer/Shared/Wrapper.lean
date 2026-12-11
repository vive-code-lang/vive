-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter
import ViveProofs.Renderer.Shared.Entry
import ViveProofs.Renderer.Shared.Execution

/-! The public C wrapper observes the same result directly from
    its staged object after the worker releases its own locals. -/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar
open Vive.C.Scalar.Shared (entryFrame)
variable {w : Worker B} {a : Adapter} {dst : Nat} {caller : Store}

theorem launched (run : a.start w xs caller = .ok values) : a.Calls w ∧ Bounded w.vars.length values := by
  unfold Adapter.start at run
  split at run <;> try contradiction
  rename_i same
  split at run <;> try contradiction
  cases run
  exact ⟨same,storage w xs⟩

theorem published (same : a.Calls w) (state : Shared.State B) :
    a.finish dst caller (Shared.leave w state) = a.finish dst caller (state.view (entryFrame w)) := by
  cases state with
  | running | undefined => rfl
  | returned ok heap =>
    cases ok
    · rfl
    simp only [Shared.leave,Shared.State.view,Adapter.finish,Adapter.publish,pointed (result_param same)]

theorem collected (same : a.Calls w) (states : Related (entryFrame w) x y) :
    a.finish dst caller (Shared.leave w x) = a.finish dst caller y.view := by
  rw [published same,states.status]

theorem invoke_eq (a : Adapter) (w : Worker) (xs : List Int) (dst : Nat) (caller : Store)
    (fuel : Nat) (texts : List String) (read : Worker.Resolver) :
    Shared.invoke a w xs dst caller fuel texts read = a.invoke w xs dst caller fuel texts read := by
  unfold Shared.invoke Adapter.invoke
  cases hit : a.start w xs caller with
  | error => rfl
  | ok values =>
    obtain ⟨same,bound⟩ := launched hit
    exact collected same (runs (activated bound))

theorem export_eq (wrapper body : String) (xs : List Int) (dst : Nat) (caller : Store) (fuel : Nat)
    (texts : List String) (read : String → Option Worker) :
    Shared.runExport wrapper body xs dst caller fuel texts read = runExport wrapper body xs dst caller fuel texts read := by
  simp only [Shared.runExport,runExport,invoke_eq]
  cases Parser.parseAdapter wrapper <;> cases read body <;> rfl

end ViveProofs.Renderer.Shared
