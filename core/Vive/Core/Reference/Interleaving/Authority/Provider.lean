-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Composition
import Vive.Core.Reference.Interleaving.Authority.Visit
import Vive.Core.Reference.Interleaving.SelectStep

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
  cases Hosted.select_step ran with
  | refused site optional _ => exact state.active_step valid (Hosted.refusedFork (policy := policy) site optional)
  | advanced _ event => exact activity state valid event

theorem Ready.hosted_step {driver : Hosted.Driver σ} {w : World × σ}
    (state : Ready plan id w.1.protocols d q t cursor) (valid : (model id).world w.1.protocols)
    (ran : Hosted.step driver p cfg policy tick w t admit = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) w.1.protocols task v.1.protocols cursor :=
  state.visit (store := fun s : World × σ => s.1.protocols) select valid ran

end Vive.Core.Reference.Interleaving.Authority
