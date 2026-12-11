-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Feedback.Program
import Vive.Core.Optimize.PipelineProof
import Vive.Core.CallBounds.Plan

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

private theorem assigned {pc : Nat} (pcs : List Nat) (initial : Std.HashMap Nat Bool)
    (hit : (pcs.foldl (fun m pc => m.insert pc true) initial)[pc]? = some take) :
    initial[pc]? = some take ∨ pc ∈ pcs ∧ take = true := by
  induction pcs generalizing initial with
  | nil => exact .inl hit
  | cons at_ pcs ih =>
    rcases ih (initial.insert at_ true) hit with result | ⟨in_,dir⟩
    · rw [Std.HashMap.getElem?_insert] at result
      split at result
      · rename_i eq
        exact .inr ⟨(beq_iff_eq.mp eq) ▸ .head _,(Option.some.inj result).symm⟩
      · exact .inl result
    · exact .inr ⟨.tail _ in_,dir⟩

def Uses (graph : Checked) (inputs : Loops.Inputs) (w : Optimizer.Procedure) :=
  let c := contextOf w.proc (inputs.arguments w.proc.decl.name)
  w.proc ∈ graph.procs ∧ Valid c w.bitDemand ∧
    ∀ (pc : Nat) take, w.wordDecisions[pc]? = some take → Tagged c pc take ∨ pc ∈ w.loops.wordTests ∧ take = true

private theorem queried {q : CheckedProc} {inputs : Loops.Inputs} {bits : BitDemand.Plan} (h : Valid (contextOf q (inputs.arguments q.decl.name)) bits) :
    Table (contextOf q (inputs.arguments q.decl.name)) (Optimizer.queried q inputs bits use_) := by
  cases use_
  · exact (decisions_sound _ _ .empty).2
  · exact h

theorem worker (source : Optimizer.WordPlan g root inputs w) (unique : Unique g)
    (member : w.proc ∈ g.procs) (ordinary : w.proc.decl.nativeLeaf.isNone) : Uses g inputs w := by
  obtain ⟨mask,plan⟩ := source
  have valid : Valid (contextOf w.proc (inputs.arguments w.proc.decl.name)) w.bitDemand := by
    rw [mask]
    exact program unique member ordinary
  refine ⟨member,valid,?_⟩
  intro pc take hit
  rw [plan,Std.HashSet.fold_eq_foldl_toList] at hit
  rcases assigned _ _ hit with there | ⟨member,yes⟩
  · exact .inl (queried valid _ _ there)
  · exact .inr ⟨by simpa using member,yes⟩

theorem planned (ran : Optimizer.run p root fresh policy options ctx = .ok result)
    (unique : Unique result.graph) (mem : w ∈ result.procedures) (ordinary : w.proc.decl.nativeLeaf.isNone) :
    Uses result.graph (Optimizer.wordInputs result.graph root result.effects options) w :=
  worker (Optimizer.run_words ran mem) unique (CallBounds.planned (Optimizer.run_planned ran mem).1).1 ordinary

end ViveProofs.Optimization.WordFacts.Feedback
