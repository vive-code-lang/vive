-- Adapter for benchmarking prepared revisions with the candidate-based planner.
import Vive.Core.RemainingPlan

open Vive.Core

@[noinline] def observeGaps (p : CheckedProc) : List Nat × Int × Int :=
  let plan := Remaining.analyze p
  let proved := p.code.toList.zipIdx.filterMap fun (ins,pc) => match ins with
    | .step (.byteLoad _ v i l) .. | .step (.byteStore v i _ l) ..
    | .step (.octetLoad _ v i l) .. => if plan.admits pc v i l.bytes then some pc else none
    | _ => none
  (proved,-1,-1)
