-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.PipelineProof
import Vive.Core.Optimize.Workers

/-! Each selected direct call still routes to a worker in the final graph. -/
namespace Vive.Core.Optimizer.Workers

def Frame.Routed (w : Frame) (p : Checked) :=
  w.toWorker ∈ CallBounds.plan p ∧ ∀ pc ∈ w.direct, ∃ target ∈ CallBounds.plan p, (w.proc.decl.name,pc) ∈ target.callers

theorem frames_routed (ran : Optimizer.run graph root fresh policy options ctx = .ok result)
    (member : w ∈ frames result.graph result.procedures inputs banked faulty finite) :
    w.Routed result.graph := by
  obtain ⟨proc,source,rfl⟩ := List.mem_map.mp member
  refine ⟨(run_planned ran source).1,?_⟩
  intro pc hit
  obtain ⟨target,chosen,called⟩ := CallBounds.direct_member hit
  obtain ⟨t,exists_,match_⟩ := List.mem_filterMap.mp chosen
  split at match_ <;> try contradiction
  cases match_
  exact ⟨_,(run_planned ran exists_).1,called⟩

theorem select_routed (all : ∀ f ∈ candidates, Frame.Routed f graph)
    (member : w ∈ select graph summaries candidates reader_ prepared) : w.toFrame.Routed graph := by
  obtain ⟨_,chosen,rfl⟩ := List.mem_map.mp member
  obtain ⟨frame,origin,rfl⟩ := List.mem_map.mp chosen
  exact all frame origin

end Vive.Core.Optimizer.Workers
