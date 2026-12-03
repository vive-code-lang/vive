-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Steps
import ViveProofs.Inference.Discovery.Projection

/-! A read from a field or propagated Result contributes a
    conditional equation on its receiving signature slot.
    A known component forces that exact nominal type. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Watching (typeAt)

def component (select : Ty → Option Ty) (source target : Var) :=
  Clause.read source (fun ty σ => FromAnchor (select ty) (σ target))

theorem component_step {q : Snapshot old} (size : n ≤ width q) (b : bounded q)
    (slot : v < n) (dest : target < n) (select : Ty → Option Ty) :
    Step n q (project v select (some target) q).2 [component select v target] := by
  have expect : Allocated (width q) (some target) := by simpa [Allocated] using Nat.lt_of_lt_of_le dest size
  refine .read size slot ?_ ?_ (fun valid missing => project_pending b expect valid size slot missing rfl)
  · intro ty σ τ eq
    exact congrArg (FromAnchor (select ty)) (eq _ dest)
  · have read := (project_reads (v := v) (select := select) b expect).discard
    exact read.congr (by
      intro σ _
      simp only [Projected,Matches,Option.some.injEq,forall_eq']
      cases typeAt q.forest v <;> simp [FromAnchor])

theorem component_forced (h : (component s i j).holds p) (receiver : Forced p i ty) (field : s ty = some t) :
    Forced p j t := fun σ m => h ty receiver σ m t field

end ViveProofs.Inference.Discovery.Conditional
