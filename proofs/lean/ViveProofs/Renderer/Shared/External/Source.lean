-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Shared.External.Execution
import ViveProofs.Renderer.Hosted

/-! The source-to-C guarantees for the provider contract hold on
    the shared store, including safety at every suspended prefix. -/
namespace ViveProofs.Renderer.Shared.External
open Vive.Core Reference Native.ScalarC.Hosted
open Vive.Compiler.Rendered.Hosted (Certified)
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Host Trace)
open Vive.C.Scalar.Shared.External (dispatch ExecutionWith)
open Renderer.Optimization (Inputs)
variable {p t : Checked} {u : Vive.C.TranslationUnit} {root symbol : String} {store : Store} {h : Host σ}
variable {ds : Option (List String)}

abbrev Linked (u : Vive.C.TranslationUnit) (sym : String) (store : Store) (host : Host σ) :=
  let read := Worker.resolve u.definitions
  ExecutionWith u.definitions host read (Shared.start read sym store)

theorem linked (c : Certified p t root symbol u ds) (bound : Bounded c.chain.image.root.worker.vars.length store) :
    Linked u symbol store h start ok dest final ↔ Hosted.Linked u symbol store h start ok dest final :=
  executed (starts (Groups.root_resolved c.chain.image) bound)

theorem source_to_c (c : Certified p t root symbol u ds) (bound : Bounded c.chain.image.root.worker.vars.length store)
    (inputs : Inputs c.chain args) (init : Hosted.Initial c store args) (host : Supplies (catalog p) h)
    (source : Hosted.Original p root policy h args m st obs endMem final) :
    endMem = m ∧ ∃ ok dest, Linked u symbol store h st ok dest final ∧ Hosted.Represents c obs ok dest := by
  simp only [linked c bound]
  exact Hosted.source_to_c c inputs init host source

theorem c_to_source (c : Certified p t root symbol u ds) (bound : Bounded c.chain.image.root.worker.vars.length store)
    (inputs : Inputs c.chain args) (init : Hosted.Initial c store args) (host : Supplies (catalog p) h)
    (run : Linked u symbol store h st ok dest final) (policy : RunPolicy) (m : Memory) :
    ∃ obs, Hosted.Original p root policy h args m st obs m final ∧ Hosted.Represents c obs ok dest :=
  Hosted.c_to_source c inputs init host ((linked c bound).mp run) policy m

private theorem legacy_prefix (path : Trace (Foreign.dispatch u.definitions) h src st dst final) :
    Hosted.Prefix u h src st dst final := by
  induction path with
  | refl => exact .empty
  | @step s _ _ _ _ _ _ issued taken _ ih =>
    cases s <;> cases issued
    exact .step taken ih

theorem defined (c : Certified p t root symbol u ds) (bound : Bounded c.chain.image.root.worker.vars.length store)
    (init : Hosted.Initial c store args) (host : Supplies (catalog p) h)
    (path : Trace (dispatch u.definitions (Worker.resolve u.definitions)) h
      (Shared.start (Worker.resolve u.definitions) symbol store) st dst final) : dst ≠ .undefined := by
  have pair := starts (texts := u.definitions) (Groups.root_resolved c.chain.image) bound
  obtain ⟨_,steps,same⟩ := Coupling.trace correspondence pair path
  exact fun bad => Hosted.defined c init host (legacy_prefix steps) (same.same_undefined.mp bad)

end ViveProofs.Renderer.Shared.External
