import Vive.Core.SlotUse
import Vive.Core.RangeFacts
import Vive.Core.Reference.Operations

namespace Vive.Core.SlotUse
open Reference

private theorem set_away {s : Slots} {d i : Nat} (v : Option Value) (away : d ≠ i) :
    (s.set! d v)[i]? = s[i]? := by simp [Array.set!_eq_setIfInBounds, away]

set_option maxHeartbeats 2400000 in
/-- Even without a write summary, an ordinary primitive cannot replace a scalar
    register outside its explicit operands. Calls use their separate transfer rule. -/
theorem unlisted_frame (unknown : Range.writtenSlots true op = none) (apart : disjoint i op = true)
    (raw : runOp policy s mem op = .ok out) : out.slots[i]? = s[i]? := by
  suffices stable : Result.Ensures (fun out : Reference.Effect => out.slots[i]? = s[i]?) (runOp policy s mem op) by
    unfold Result.Ensures at stable
    exact stable out raw
  cases op <;> try contradiction
  case host h =>
    unfold Result.Ensures
    intro out ran
    rcases (Reference.host_frame ran).2 with unchanged | ⟨d,v,dest,changed⟩
    · rw [unchanged]
    · have away : d ≠ i := by
        intro same
        subst d
        cases h <;> simp_all [disjoint,Operation.foldOperands,Operation.traverse,HostView.Operation.destination]
      rw [changed]
      exact set_away _ away
  case alloc d size =>
    unfold Result.Ensures
    intro out result
    obtain ⟨_, _, h⟩ := Reference.alloc_frame result
    have away : d ≠ i := by intro same; subst d; simp [disjoint,Operation.foldOperands,Operation.traverse] at apart
    rcases h with ⟨_, same⟩ | ⟨_, _, same⟩
    · rw [same]
    · rw [same]; exact set_away _ away
  case fromWords d items =>
    unfold Result.Ensures
    intro out result
    have away : d ≠ i := by intro same; subst d; simp [disjoint,Operation.foldOperands,Operation.traverse] at apart
    rcases Reference.from_words_frame result with same | ⟨_, same⟩
    · rw [same]
    · rw [same]; exact set_away _ away
  all_goals simp [disjoint,Operation.foldOperands,Operation.traverse] at apart
  all_goals simp only [runOp, Result.ensures_bind, Result.ensures_pure, Result.ensures_throw]
  all_goals
    iterate 7
      all_goals try intros
      all_goals try simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw, set_away]
      all_goals try split
  all_goals try simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw, set_away]

end Vive.Core.SlotUse
