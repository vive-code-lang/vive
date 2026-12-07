-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Allocation
import ViveProofs.Diagnostics.Debug.Optimization
import ViveProofs.Optimization.BitDemand.Calls.Lowering

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

open SSA.WordFacts (contextOf)
open Native (Lowering)
open BitDemand.Calls (Policy Lowered formals)

theorem checked (ran : check p = .ok out) : All out :=
  let ⟨_,h⟩ := check_bodies ran
  issued h

theorem rechecked {image : KeyLower.ConcreteImage} (ran : image.recheck = .ok out) : All out :=
  let ⟨_,h⟩ := image.recheck_bodies ran
  issued h

theorem optimized (valid : All g) (ran : Optimizer.run g root fresh bounds opts ctx = .ok result) : All result.graph := by
  intro q mem
  obtain ⟨_,prev,_,_,edge⟩ := Diagnostics.Debug.Optimization.traced ran mem
  exact edge.keeps (valid _ prev)

theorem lowered (valid : All g)
    (ran : Lowering.prepare g root stem watch fresh boundary layout inputPlan bounds opts separate imports abi = .ok out) :
    All out.graph := by
  obtain ⟨_,run,eq,_⟩ := Native.Bounds.prepared_program ran
  rw [eq]
  exact optimized valid run

def AtJoin (policy : Policy) (fs : Vive.Core.BitDemand.Formals) (q : CheckedProc) :=
  let c := contextOf q (fs q.decl.name)
  let d := policy.demand fs q
  ∀ pc home p, c.params[SSA.Value.param pc home]? = some p → ∀ edge v, (edge,v) ∈ p.incoming →
    BitDemand.Within (BitDemand.Worklist.mask d (.param pc home)) (BitDemand.Worklist.taken d v)

theorem joins (policy : Policy) (fs : Vive.Core.BitDemand.Formals) (q : CheckedProc) (made : q.graph.Generated) :
    AtJoin policy fs q := by
  intro pc home p hit e v mem
  exact demand (context q made _) (policy.solution fs q).closed hit mem

/-- The shared masks of every worker at this actual lowering
satisfy the obligations of the original incoming edges. This
covers both forward joins and loop backedges after cloning. -/
theorem prepared (valid : All g)
    (ran : Lowering.prepare g root stem watch fresh boundary layout inputPlan bounds opts separate imports abi = .ok out)
    (names : ViveProofs.Optimization.WordFacts.Feedback.Unique out.graph) :
    let fs := formals out.graph root opts {lookup := imports,isCallback := abi.isCallback}
    ∃ policy, Lowered out root fs policy ∧ ∀ q ∈ out.graph.procs, AtJoin policy fs q := by
  obtain ⟨policy,ps⟩ := BitDemand.Calls.prepared ran names
  exact ⟨policy,ps,fun q mem => joins _ _ q (lowered valid ran q mem)⟩

end ViveProofs.Optimization.Parameters
