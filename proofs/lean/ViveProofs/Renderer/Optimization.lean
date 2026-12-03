-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import ViveProofs.Renderer.Workers.Parameters

/-!
# Complete C workers after source-graph optimization

The optimizer certificate compares the observations of the original
worker and a typed reconstruction of the optimized worker. The C
certificate matches the latter to its final definition text. In both
directions a completed execution has a corresponding return with the
same public slots and status. Fuel may differ across optimization.
The closed provider describes ordinary Reference execution.
-/

namespace ViveProofs.Renderer.Optimization
open Vive.Core Reference Reference.Machine
open Vive.Compiler.Rendered (Chain)
open Vive.Compiler.Optimization (observed Outcome)
open Vive.C.Scalar
open Renderer.Workers (Aligned Distinct Initialized)

abbrev Observation := Option (Bool × List (Option Value))
variable {result : Observation}

def Completed (p : Checked) (q : CheckedProc) (policy : RunPolicy) (args : Slots) (m : Memory)
    (result : Observation) (final : Memory) :=
  ∃ fuel out, exec p policy fuel (frame q args) [] m = .ok (out,final) ∧ observed q.decl.args.length out = result

private theorem completed_iff (found : p.findProc? root = some q) :
    Completed p q policy args m result final ↔ Outcome p root policy Provider.closed args m () result final () := by
  constructor
  · rintro ⟨fuel,out,ran,seen⟩
    exact ⟨q,out,found,Provider.Execution.of_exec ran,seen⟩
  · rintro ⟨_,out,proc,ran,seen⟩
    cases Option.some.inj (found.symm.trans proc)
    obtain ⟨_,fuel,done⟩ := ran.closed
    exact ⟨fuel,out,done,seen⟩

abbrev Inputs (chain : Chain p t root symbol unit I) (args : Slots) :=
  FrameOccupancy.Composition.Inputs p.records chain.original.decl args

/-- Optimization preserves completed public observations in both directions. -/
theorem completed_certificate (proof : Vive.Compiler.Optimization.Certificate source target root)
    (left : source.findProc? root = some proc) (right : target.findProc? root = some worker)
    (inputs : FrameOccupancy.Composition.Inputs source.records proc.decl args) :
    Completed source proc policy args m result final ↔ Completed target worker policy args m result final := by
  have supply : Provider.Supplies source (Provider.closed (σ := Unit))
      (FrameOccupancy.Composition.Supply source.records) := by
    intro _ _ _ _ _ _ _ _ _ _ reply
    exact reply.elim
  rw [completed_iff left, completed_iff right]
  exact proof.outcomes (proof.requires_of left inputs supply)

theorem transfer (chain : Chain p t root symbol unit I) (selected : chain.target.graph.findProc? root = some q)
    (inputs : Inputs chain args) :
    Completed p chain.original policy args m result final ↔
      Completed chain.target.graph q policy args m result final :=
  completed_certificate chain.optimization chain.selected selected inputs

theorem completed_optimized_iff (chain : Chain p t root symbol unit) (inputs : Inputs chain args) :
    Completed p chain.original policy args m result final ↔
      Completed chain.target.graph chain.image.proc policy args m result final :=
  transfer chain chain.image.selected inputs

/-- The parameter projection of an aligned target frame is the exact
    observable source outcome. Private locals can differ. -/
def Represents (chain : Chain p t root symbol unit) (addr : Address) (result : Observation)
    (ok : Bool) (store : Store) : Prop :=
  ∃ slots, observed chain.image.proc.decl.args.length (.returned ok slots) = result ∧
    Aligned chain.image.definition.worker addr store slots

structure Initial (chain : Chain p t root symbol unit) (addr : Address) (store : Store) (args : Slots) : Prop where
  distinct : Distinct chain.image.definition.worker addr
  initialized : Initialized chain.image.proc (entrySlots chain.image.proc args)
  aligned : Aligned chain.image.definition.worker addr store (entrySlots chain.image.proc args)

/-- Every completed source run reaches a matching C return, with
    the same public value or refusal and the original memory. -/
theorem source_to_c (chain : Chain p t root symbol unit) (inputs : Inputs chain args)
    (init : Initial chain addr store args) (done : Completed p chain.original policy args m result final) :
    final = m ∧ ∃ fuel ok dest, runWorker chain.image.definition.text addr fuel store = .returned ok dest ∧
      Represents chain addr result ok dest := by
  obtain ⟨fuel,out,ran,seen⟩ := (completed_optimized_iff chain inputs).mp done
  obtain ⟨ok,slots,dest,rfl,mem,worker,aligned⟩ :=
    Workers.validated_return chain.image chain.target.checked.typed init.initialized init.distinct init.aligned ran
  exact ⟨mem,fuel,ok,dest,worker,slots,seen,aligned⟩

/-- Every C return is realized by a complete source run. Typing of the
    intermediate proves progress for every block of the actual C worker. -/
theorem c_to_source (chain : Chain p t root symbol unit) (inputs : Inputs chain args)
    (init : Initial chain addr store args) (ran : runWorker chain.image.definition.text addr fuel store = .returned ok dest)
    (policy : RunPolicy) (m : Memory) :
    ∃ result, Completed p chain.original policy args m result m ∧ Represents chain addr result ok dest := by
  have agreement := Workers.validated_agreement (policy := policy) (m := m) chain.image chain.target.checked.typed
    init.distinct init.initialized init.aligned fuel
  rw [ran] at agreement
  obtain ⟨slots,done,aligned⟩ := agreement
  exact ⟨_,(completed_optimized_iff chain inputs).mpr ⟨fuel,_,done,rfl⟩,slots,rfl,aligned⟩

theorem defined (chain : Chain p t root symbol unit) (init : Initial chain addr store args)
    (policy : RunPolicy) (m : Memory) (fuel : Nat) :
    runWorker chain.image.definition.text addr fuel store ≠ .undefined := by
  have agreement := Workers.validated_agreement (policy := policy) (m := m) chain.image chain.target.checked.typed
    init.distinct init.initialized init.aligned fuel
  intro invalid
  rw [invalid] at agreement
  exact agreement

end ViveProofs.Renderer.Optimization
