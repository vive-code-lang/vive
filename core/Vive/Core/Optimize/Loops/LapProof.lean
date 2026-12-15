import Vive.Core.Optimize.Loops.Lap
import Vive.Core.FixedGroupBounds

namespace Vive.Core.Loops
open Reference

open Reference.Machine in
/-- A checked loop retests the actual current word on every entry and backedge. -/
theorem Spine.header_step (loop : Spine p) (seen : readArg slots (.reg loop.index) = .ok i)
    (bound : readArg slots loop.limit = .ok stop) :
    advance prog policy ⟨p,loop.head,slots⟩ stack mem =
      .ok (.next ⟨p,if i < stop then loop.first else loop.finish,slots⟩ stack mem) := by
  have effect : runOp policy slots mem (.cmp .lt (.reg loop.index) loop.limit) =
      .ok ⟨IR.Cmp.lt.eval i stop,slots,mem⟩ := by
    simp [runOp,seen,bound,bind,Except.bind,pure,Except.pure]
  by_cases inside : i < stop <;>
    simp [advance,loop.header,effect,IR.Cmp.eval,inside,bind,Except.bind,pure,Except.pure]

open Reference.Machine in
/-- A backedge reaches the same header with every slot, continuation and byte intact. -/
theorem Spine.back_step (loop : Spine p) :
    advance prog policy ⟨p,loop.latch,slots⟩ stack mem =
      .ok (.next ⟨p,loop.head,slots⟩ stack mem) := by
  simp [advance,loop.back,bind,Except.bind,pure,Except.pure]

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
      have advanced := (effect read ⟨_,_,one.atEdge member⟩).2
      simpa [UInt64.add_assoc] using ih rest advanced

theorem Runs.kept (ran : Runs p policy stop pcs entry final) (stable : keeps p slot stop pcs = true) :
    final[slot]? = entry[slot]? := by
  induction ran with
  | done => rfl
  | step raw rest ih =>
    rw [keeps_cons] at stable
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
