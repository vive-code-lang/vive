-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Cost
import ViveProofs.Optimization.BitDemand.Calls.Pending

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

inductive Trace {fs : Vive.Core.BitDemand.Formals} (net : Network g) : Round g fs → List String → Option (Round g fs) → Prop where
  | done : r.queue.items = [] → Trace net r [] (some r)
  | exceeds : r.queue.items = n :: tail → cost net n > r.budget → Trace net r [] none
  | next {n tail r names out} : r.queue.items = n :: tail → cost net n ≤ r.budget →
      Trace net (visit net r n tail) names out → Trace net r (n :: names) out

variable {net : Network g} {r : Round g fs}

theorem Trace.result (h : Trace net r names out) : stabilize net r = out := by
  induction h with
  | done ready => rw [stabilize,ready]
  | exceeds head excess => rw [stabilize,head]; exact if_pos excess
  | next head inside _ ih =>
    rw [stabilize,head]
    exact (if_neg (Nat.not_lt_of_ge inside)).trans ih

theorem terminates (net : Network g) (paid : Charged net) (r : Round g fs) :
    ∃ names, Trace net r names (stabilize net r) := by
  rw [stabilize]
  cases head : r.queue.items with
  | nil => exact ⟨[],.done head⟩
  | cons n tail =>
    dsimp only
    split
    · exact ⟨[],.exceeds head (by assumption)⟩
    · have ok : cost net n ≤ r.budget := Nat.le_of_not_gt (by assumption)
      obtain ⟨names,h⟩ := terminates net paid (visit net r n tail)
      exact ⟨_,.next head ok h⟩
termination_by rank net r
decreasing_by exact decreases paid head ok

theorem stabilize_iff (paid : Charged net) : stabilize net r = out ↔ ∃ names, Trace net r names out := by
  constructor
  · rintro rfl; exact terminates _ paid _
  · rintro ⟨_,h⟩; exact h.result

theorem Trace.finished (h : Trace net r names out) (coh : Connected net) (ready : Ready net r) :
    ∀ s, out = some s → Stable net s := by
  induction h with
  | done empty =>
    intro s eq
    cases Option.some.inj eq
    exact ready.stable empty
  | exceeds => simp
  | next head _ _ ih => exact ih (ready.visit coh head)

/-- An entry is republished if any of its input policies or its own
requested exits change. At successful stabilization every active
worker's publication agrees with its analysis under the final maps. -/
theorem finalized (names : WordFacts.Feedback.Unique g) (net : Network g) (actual : net = selected g root)
    (ran : stabilize net (begin net fs) = some s) : Stable net s := by
  subst net
  obtain ⟨_,trace⟩ := (stabilize_iff (charged names)).mp ran
  exact trace.finished (connected_graph names) (.start _ _) s rfl

def spent (net : Network g) (names : List String) := (names.map (cost net)).sum

def Accounted (net : Network g) (names : List String) (budget : Nat) : Option (Round g fs) → Prop
  | some last => spent net names + last.budget = budget
  | none => ∃ k, spent net names ≤ budget ∧ budget < spent net names + cost net k

theorem Trace.accounted (h : Trace net r names out) : Accounted net names r.budget out := by
  induction h with
  | done => simp [Accounted,spent]
  | exceeds _ excess => exact ⟨_,Nat.zero_le _,by simpa [spent] using excess⟩
  | @next n tail r names out _ ok _ ih =>
    have budget : (visit net r n tail).budget = r.budget - cost net n := visit_budget
    rw [budget] at ih
    cases out with
    | none =>
      obtain ⟨k,used,more_⟩ := ih
      refine ⟨k,?_,?_⟩ <;> simp only [spent,List.map_cons,List.sum_cons] at * <;> omega
    | some t =>
      simp only [Accounted,spent,List.map_cons,List.sum_cons] at *
      omega

end ViveProofs.Optimization.BitDemand.Calls
