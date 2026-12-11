import Vive.Core.IR.Operands.Laws
import Vive.Core.SlotUse
import Vive.Core.RangeFacts
import Vive.Core.Reference.Primitive.Eval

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
  all_goals simp [disjoint,Operation.foldOperands,Operation.traverse] at apart
  all_goals simp only [runOp, Result.ensures_bind, Result.ensures_pure, Result.ensures_throw]
  all_goals
    iterate 7
      all_goals try intros
      all_goals try simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw, set_away]
      all_goals try split
  all_goals try simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw, set_away]

end Vive.Core.SlotUse
