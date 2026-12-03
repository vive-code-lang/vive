-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Composition
import Vive.Core.Reference.Interleaving.Authority.Execution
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
    (state : Ready plan id w.protocols d q (.active a)) (valid : (model id).world w.protocols)
    (act : Hosted.Activity driver p cfg policy a w host task next after) :
    Move plan id d q (action cfg a) w.protocols task next.protocols := by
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
  rintro a d q ⟨w,h⟩ task ⟨next,h'⟩ state valid ran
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
    (state : Ready plan id w.1.protocols d q t) (valid : (model id).world w.1.protocols)
    (ran : Hosted.step driver p cfg policy tick w t admit = .ok (task,v)) :
    Move plan id d q (selected cfg tick t) w.1.protocols task v.1.protocols :=
  state.visit (store := fun s : World × σ => s.1.protocols) select valid ran

abbrev hostedActions (driver : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy)
    (admit : Nat → Activation → Bool) :=
  actions cfg (fun tick w t => Hosted.step driver p cfg policy tick w t (admit tick))

/-- The protocol-store guarantee requires no assumptions about the
    contents of a provider's ordinary replies. Other properties such as
    slot typing and byte ownership use their own provider contracts. -/
theorem Ready.hosted {driver : Hosted.Driver σ} {w : World × σ}
    (initial : Ready plan id w.1.protocols d q t) (valid : (model id).world w.1.protocols)
    (ran : Hosted.run driver p cfg policy t w ticks admit = .ok (task,v)) :
    Ready plan id v.1.protocols d q task ∧
      Trace id w.1.protocols (hostedActions driver p cfg policy admit t w ticks) v.1.protocols := by
  induction ticks generalizing t w with
  | nil => cases ran; exact ⟨initial,.empty valid⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_⟩,one,next⟩ := Result.bind_ok ran
    obtain ⟨mid,world,_,seen⟩ := initial.hosted_step valid one
    obtain ⟨ready,trace⟩ := ih mid world next
    simp only [hostedActions,actions,one]
    exact ⟨ready,trace.prepend valid seen⟩

theorem after_hosted (plan : Plan p) (member : q ∈ p.procs) {grants : Grants}
    (entry : q.decl.capabilities.entry.model = grants.entry) (memory : Memory) (args : Slots) (id : Nat) :
    let (t,w) := boot q args grants memory id
    Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (task,v) →
      Ready plan id v.1.protocols grants.territory q task ∧
        Trace id grants.shared (hostedActions driver p cfg policy admit t (w,host) ticks) v.1.protocols := by
  intro ran
  obtain ⟨initial,valid⟩ := start plan q member grants entry args memory id
  exact initial.hosted valid ran

end Vive.Core.Reference.Interleaving.Authority
