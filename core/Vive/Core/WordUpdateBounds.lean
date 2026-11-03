import Vive.Core.Optimize.WordUpdate
import Vive.Core.Reference.Machine

namespace Vive.Core.WordUpdate
open Reference Reference.Machine

/-- This equality includes vacant and ill-typed slots as well as successful word reads. -/
theorem Matches.runOp_eq (matched : Matches op i delta) :
    runOp policy s m op = runOp policy s m (.bin .add i (.reg i) (.lit delta)) := by
  have literal (n : UInt64) : readArg s (.lit n) = .ok n := rfl
  cases matched with
  | add => rfl
  | addLeft i n =>
    cases read : readArg s (.reg i) <;>
      simp [runOp,read,literal,IR.Bin.eval,UInt64.add_comm,bind,pure,Except.bind,Except.pure]
  | sub i n =>
    cases read : readArg s (.reg i) <;>
      simp [runOp,read,literal,IR.Bin.eval,UInt64.sub_eq_add_neg,bind,pure,Except.bind,Except.pure]

theorem At.advance_eq (step : At proc pc i delta yes no)
    (effect : runOp policy s m (.bin .add i (.reg i) (.lit delta)) = .ok ⟨true,slots,mem⟩) :
    advance program policy ⟨proc,pc,s⟩ stack m = .ok (.next ⟨proc,yes,slots⟩ stack mem) := by
  obtain ⟨op,hit,matched⟩ := step
  have raw := matched.runOp_eq.trans effect
  cases matched <;> simp [advance,hit,raw,bind,pure,Except.bind,Except.pure]

/-- Advancing a live word leaves the remaining frame and memory intact. -/
theorem At.advanceWord (step : WordUpdate.At p pc home delta yes no)
    (read : readArg s (.reg home) = .ok word) :
    advance program policy ⟨p,pc,s⟩ stack m =
      .ok (.next ⟨p,yes,s.set! home (some (.word (word+delta)))⟩ stack m) :=
  step.advance_eq (by
    have literal : readArg s (.lit delta) = .ok delta := rfl
    simp [runOp,read,literal,IR.Bin.eval,bind,pure,Except.bind,Except.pure])

end Vive.Core.WordUpdate
