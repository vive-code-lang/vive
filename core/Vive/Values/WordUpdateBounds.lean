import Vive.Values.Optimize.WordUpdate
import Vive.Values.Reference.Machine

namespace Vive.Values.WordUpdate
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

end Vive.Values.WordUpdate
