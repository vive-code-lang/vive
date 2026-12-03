-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Demand.Step
import ViveProofs.Renderer.Words.Demand.Product
import ViveProofs.Renderer.Words.Demand.History

/-! 
# Demand of physical word homes

`selected` relates every emitted worker variant to the source
analyses that choose its physical storage. `execution` follows a
reference history with the low-word projection applied after every
instruction. `Law.restore` recovers the same values in all actuals on
both call exits, including repeated mutable homes. `step` and
`product` derive the operand values needed by the scalar C reader
from the physical word frame, with frame preservation on separate
live homes. The product proof handles both orders and swapped inputs.
 -/
namespace ViveProofs.Renderer.Words.Demand
open Vive.Core

open Native Reference
open WordDemand (project)
open Vive.Analysis (Visit)

theorem selected (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l)
    (member : w ∈ (l.planWorkers words kernels).workers) (variant : Optimizer.Workers.WorkerVariant) :
    let e := variantFrame variant w.toEmitter
    Chosen e.toProcedure ∧ Width.Scoped l.graph e.toProcedure := by
  unfold Lowering.planWorkers at member
  obtain ⟨plan,inner,rfl⟩ := List.mem_map.mp member
  obtain ⟨frame_,hit,eq⟩ := Optimizer.Workers.select_member inner
  change Chosen plan.toProcedure ∧ Width.Scoped l.graph plan.toProcedure
  rw [eq]
  exact ⟨prepared ran hit,Width.prepared ran hit⟩

/-- In every selected worker variant, the frame formed with the
    declared argument count starts the stored execution at the same
    entry. At every reached PC the projected state preserves all
    caller-visible formals. Each step retains its operation's status
    and memory by Law.step. -/
theorem execution (ran : Lowering.prepare graph entry names observe fresh loans layout inputs policy opts separate imports abi = .ok l)
    (member : w ∈ (l.planWorkers words kernels).workers) (variant : Optimizer.Workers.WorkerVariant)
    (arity : args.size = w.proc.decl.args.length)
    (visit : Visit (RawStep w.proc mode) (entrySlots w.proc args) pc slots) :
    ∃ mask, Match (variantFrame variant w.toEmitter) mask ∧
      Visit (StoredStep mask w.proc mode) (entrySlots w.proc args) pc (project mask slots) ∧
      ∀ i < w.proc.decl.args.length, (project mask slots)[i]? = slots[i]? := by
  obtain ⟨m,link⟩ := (selected ran member variant).1
  have law : Law w.proc w.storedWords m := link.1
  have stored := law.history visit
  rw [law.entry arity] at stored
  exact ⟨m,link,stored,fun _ h => law.returned h⟩

end ViveProofs.Renderer.Words.Demand
