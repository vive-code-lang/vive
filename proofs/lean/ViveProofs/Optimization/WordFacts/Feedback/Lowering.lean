-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Feedback.Decisions
import Vive.Core.Native.BoundsProof

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

open Native
def assumptions (g : Checked) (root : String) (opts : Optimizer.Options) (ctx : EffectContext) :=
  Optimizer.wordInputs g root (EffectPlan.build g (InputPlan.analyze g) ctx) opts

theorem realized (ran : Optimizer.run graph root fresh policy opts ctx = .ok result_)
    (unique : Unique result_.graph) (mem : w ∈ result_.procedures) (ordinary : w.proc.decl.nativeLeaf.isNone) :
    Uses result_.graph (assumptions result_.graph root opts ctx) w := by
  rw [assumptions,←Optimizer.run_effects ran]
  exact planned ran unique mem ordinary

theorem prepared {w : Optimizer.Procedure} (ran : Lowering.prepare graph root names observe_ fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (unique : Unique l.graph) (belongs : ∃ frame ∈ l.workerFrames, w = frame.toProcedure)
    (ordinary : w.proc.decl.nativeLeaf.isNone) :
    Uses l.graph (assumptions l.graph root opts {lookup := imports, isCallback := abi.isCallback}) w := by
  obtain ⟨pr,done,eq,_,members⟩ := Bounds.prepared_workers ran
  obtain ⟨f,mem,rfl⟩ := belongs
  rw [eq] at unique ⊢
  exact realized done unique (members f mem) ordinary

end ViveProofs.Optimization.WordFacts.Feedback
