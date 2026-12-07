-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Feedback.Lowering
import ViveProofs.Renderer.Words.Decisions

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

open Native Reference
open Vive.Compiler.Optimization.WordDecisions (selected)
open Renderer.Words.Decisions (emits)

/-- The frame selected for C emission uses the scalar facts of the
actual lowering pass. The source program certificate includes both
sequential calls and sibling launches from the parent's earlier frame. -/
theorem transfer {w : WorkerPlan}
    {gate : Option (GuardedAccess w.proc w.elisions.descriptors)} {fp window : Bool}
    (ran : Lowering.prepare graph root names observe_ fresh boundary layout inputs policy opts separate imports abi = .ok l)
    (unique : Unique l.graph)
    (cert : Physical.Program l.graph root (assumptions l.graph root opts {lookup := imports, isCallback := abi.isCallback}).arguments mode true)
    (worker : w ∈ (l.planWorkers reader_ kernels).workers) (ordinary : w.proc.decl.nativeLeaf.isNone)
    (entry : l.graph.findProc? root = some first)
    (entered : Provider.Arrival l.graph runPolicy (mode.grant l.graph) first initial w.proc start)
    (path : Provider.History l.graph runPolicy (mode.grant l.graph) w.proc start pc s)
    (site : w.proc.code[pc]? = some (.step (.cmp cmp a b) i j))
    (fixed : w.toProcedure.wordDecision? pc cmp a b = some take)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (loop : pc ∈ w.loops.wordTests → cmp.eval x y = true) :
    cmp.eval x y = take ∧
      Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.cmp cmp a b) i j body gate fp window =
        .ok (Vive.C.go (if cmp.eval x y then i else j)) := by
  have source := prepared ran unique (selected (variant := variant) worker) ordinary
  have state := cert.frame (cert.arrived entry rfl entered) path
  have same : cmp.eval x y = take := by
    rcases source.decision state path.toRaw site fixed left right with eq | ⟨test,rfl⟩
    · exact eq
    · exact loop test
  refine ⟨same,?_⟩
  rw [same]
  exact emits fixed

end ViveProofs.Optimization.WordFacts.Feedback
