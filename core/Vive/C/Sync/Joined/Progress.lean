-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Table

/-! Reconcile an arbitrary interleaving of the local actor paths with the actual primitive history. The request determines the next actor. The current physical state determines the only possible response and the resulting protocol phase. At joint completion the counter has the replacement plus the cleanup increment. -/
namespace Vive.C.Sync.Joined

open Scheduled (History Step Note)
variable {s : Phase} {p : Pair} {base : Atomic.Heap}
variable (lib : Atomic.Checked text) (ok : p.c.active seed) (different : p.token ≠ p.count)

private theorem terminal (end_ : s.agents = stop_) : s = .done := by cases s <;> first | rfl | contradiction

include lib ok different

theorem Steps.agree (actors : Steps p agents xs) (here : s.agents = agents)
    (hist : History text (p.scene base seed s) xs table) :
    Journal p seed s xs ∧ table = p.scene base seed .done := by
  induction actors generalizing s with
  | done =>
    cases terminal here
    cases hist
    exact ⟨.done,rfl⟩
  | step side req rest ih =>
    rw [←here,request p seed] at req
    obtain ⟨⟨note,next_⟩,pred,same⟩ := Option.map_eq_some'.mp req
    have ready := forecast (h := base) ok different pred
    cases hist with
    | step old next =>
      obtain ⟨rfl,rfl⟩ := (received lib old).same ready same.symm
      have jump := progress ok pred
      rw [here] at jump
      obtain ⟨journal,result⟩ := ih jump.symm next
      exact ⟨.step side pred journal,result⟩

theorem Both.agree (actors : Both p.c p.token p.count xs)
    (hist : History text (p.scene base seed .entry) xs table) :
    Journal p seed .entry xs ∧ table = p.scene base seed .done :=
  actors.stages.agree lib ok different rfl hist

end Vive.C.Sync.Joined
