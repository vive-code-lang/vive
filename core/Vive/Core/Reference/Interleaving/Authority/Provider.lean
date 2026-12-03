-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Composition
import Vive.Core.Reference.Interleaving.Authority.Visit
import Vive.Core.Reference.Interleaving.Host

/-! Provider waits and replies are observed through the production hosted
    scheduler. The provider can change its private state, a call's slots
    and Reference memory. The service retains its protocol authority
    across each such transition. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions Grants)
variable {id : Nat} {p : Checked} {plan : Plan p}

private theorem activity {w : World} {a : Activation}
    (state : Ready plan id w.protocols d q (.active a) cursor) (valid : (model id).world w.protocols)
    (act : Hosted.Activity driver p cfg policy a w host task next after) :
    Move plan id d q (action cfg a) w.protocols task next.protocols cursor := by
  cases act with
  | ordinary ran => exact state.active_step valid ran
  | waiting site _ _ _ _ =>
    simp only [action,site]
    exact Steady.move ⟨state,rfl⟩ valid
  | returned site _ resolved native _ =>
    cases state with | active stack point =>
    simp only [action,site]
    exact Steady.move ⟨.active stack (point.provider site resolved native _),rfl⟩ valid

private theorem select {driver : Hosted.Driver σ} :
    Preserves plan id cfg (fun s : World × σ => s.1.protocols) (Hosted.select driver p cfg policy admit) := by
  rintro a d q ⟨w,h⟩ task ⟨next,h'⟩ cursor state valid ran
  unfold Hosted.select at ran
  have either {guard : Bool} {l r x : Result (Task × World × σ)}
      (eq : (if guard then l else r) = x) : l = x ∨ r = x := by
    split at eq <;> first | exact .inl eq | exact .inr eq
  rcases either ran with ran | ran
  · cases step : Scheduler.active p cfg {policy with admitParallel := false} a w <;>
      simp [step,Except.map] at ran
    obtain ⟨eq,updated,_⟩ := ran
    rw [← eq, ← updated]
    exact state.active_step valid step
  · unfold Hosted.advance at ran
    cases step : Hosted.observe driver p cfg policy a w h <;> simp [step,Except.map] at ran
    rename_i result
    obtain ⟨_,act⟩ := result
    cases ran
    exact activity state valid act

theorem Ready.hosted_step {driver : Hosted.Driver σ} {w : World × σ}
    (state : Ready plan id w.1.protocols d q t cursor) (valid : (model id).world w.1.protocols)
    (ran : Hosted.step driver p cfg policy tick w t admit = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) w.1.protocols task v.1.protocols cursor :=
  state.visit (store := fun s : World × σ => s.1.protocols) select valid ran

end Vive.Core.Reference.Interleaving.Authority
