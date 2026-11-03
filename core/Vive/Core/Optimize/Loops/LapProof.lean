import Vive.Core.Optimize.Loops.Lap
import Vive.Core.FixedGroupBounds

namespace Vive.Core.Loops
open Reference

/-- Actual checked transitions along the copied spine. A side exit leaves
    the trace at the original instruction with its current state. -/
inductive Runs (p : CheckedProc) (policy : RunPolicy) (stop : Nat) : List Nat → Slots → Slots → Prop where
  | done : Runs p policy stop [] s s
  | step : RawStep p policy pc s (pcs.head?.getD stop) t →
      Runs p policy stop pcs t final → Runs p policy stop (pc::pcs) s final

theorem Advances.follow (changes : Advances p index stop pcs delta)
    (ran : Runs p policy stop pcs entry final) (read : readArg entry (.reg index) = .ok word) :
    readArg final (.reg index) = .ok (word + delta) := by
  induction changes generalizing entry word with
  | done => cases ran; simpa using read
  | step one tail ih =>
    cases ran with
    | step raw rest =>
      obtain ⟨ok,member,_,effect⟩ := FixedGroups.raw_edge raw
      obtain ⟨e,_,same⟩ := one.atEdge member
      have advanced := (effect read e).2
      rw [same] at advanced
      simpa [UInt64.add_assoc] using ih rest advanced

theorem Runs.kept (ran : Runs p policy stop pcs entry final) (stable : keeps p slot stop pcs = true) :
    final[slot]? = entry[slot]? := by
  induction ran with
  | done => rfl
  | step raw rest ih =>
    obtain ⟨all,tail⟩ := Bool.and_eq_true_iff.mp stable
    obtain ⟨ok,member,unchanged,_⟩ := FixedGroups.raw_edge raw
    have edge := List.all_eq_true.mp all _ member
    exact (ih tail).trans (unchanged _ (by simpa using edge))

theorem Runs.keptArg (ran : Runs p policy stop pcs entry final) (stable : keepsArg p stop pcs arg = true) :
    readArg final arg = readArg entry arg := by
  cases arg with
  | lit => rfl
  | reg i => exact readArg_reg_congr (ran.kept stable)

end Vive.Core.Loops
