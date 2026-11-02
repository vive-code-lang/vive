import Vive.Core.Difference.Plan

open Vive.Core

@[noinline] def observeGaps (p : CheckedProc) : List Nat × Int × Int :=
  let plan := GapPlan.planAccesses p
  let proved := p.code.toList.zipIdx.filterMap fun (i,pc) => do
    let u ← GapPlan.access pc i
    guard (plan.proveGap pc u.high u.low u.width)
    return pc
  (proved,plan.projectedEdges,plan.visits)
