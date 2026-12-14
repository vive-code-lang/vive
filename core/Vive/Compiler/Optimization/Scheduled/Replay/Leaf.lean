-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Launch

/-! Expand a scheduler visit at an active leaf. The target access
is the physical operation of the selected source callee. -/
namespace Vive.Compiler.Optimization.Scheduled.Replay
open Core Reference Scheduler
open Banks (Context state Rows atFrame parked keys)
variable {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {names : Names}
variable {a b : Context} {pc width i y n : Nat} {s t : Slots} {held : Standard.Local} {ls rs : Rows} {w : World}

private theorem inlineStep (path : Chain p policy names width a b) (live : Live p policy a.proc b.proc pc s s ls rs)
    (access : Access p a.proc pc name xs op) (one : a.proc.code[pc]? = some (.step (.call name ts xs []) y n))
    (two : b.proc.code[pc]? = some (.step op y n)) (scalar : Banks.scalar op) :
    MatchStep p q cfg policy names width i (.active (atFrame a pc s held ls)) (.active (atFrame b pc s held rs)) w := by
  intro z v moved
  have step_ : Banks.tick q cfg policy i (state b pc s held rs w) = some (z,v) := by
    simp only [Banks.tick,state,Option.bind,moved,Except.toOption]
  rw [Banks.plain_tick two scalar] at step_
  obtain ⟨out,raw,post⟩ := Option.bind_eq_some.mp step_
  cases post
  have op_ := Result.toOption_ok.mp raw
  have size := live.past.width
  refine ⟨3,_,by omega,by omega,access.expand one size op_,.active path ?_⟩
  obtain ⟨child,_,ret⟩ := InlineAccess.apply (Transport.entry s xs access.proc) access.mapped (size.symm ▸ access.publication) op_
  have prior := live.past.resumed (ok := out.ok) (t := child.slots) one
  rw [ret.slots] at prior
  exact live.keep prior (live.here.next two (runOp_successor op_)) rfl rfl Banks.changes_keeps

theorem leaf (path : Chain p policy names width a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (linked : Linked p q names) (history : Support p policy names (state a pc s held ls w)) :
    MatchStep p q cfg policy names width i (.active (atFrame a pc s held ls)) (.active (atFrame b pc t held rs)) w := by
  obtain ⟨_,_,one,two,usual|⟨_,extra⟩⟩ := path.code.sites pc live.here
  · exact single (sync (basic linked path live history one two usual))
  unfold Change at extra
  have agree := live.agree
  split at extra
  · obtain ⟨rfl,visible⟩ := extra
    exact single (return_ path live one two visible)
  · obtain ⟨clear,rfl,fork⟩ := extra
    rw [clear] at agree
    cases unmasked agree
    exact single (launch path live one two fork linked)
  · obtain ⟨clear,rfl,rfl,scalar,inline_⟩ := extra
    rw [clear] at agree
    cases unmasked agree
    exact inlineStep path live ((access? _ _ _ _ _ _).get inline_) one two scalar
  · contradiction

end Vive.Compiler.Optimization.Scheduled.Replay
