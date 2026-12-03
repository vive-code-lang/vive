-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Tracked
import Vive.Core.Reference.Interleaving.Closed

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Interleaving.Hosted (Driver Activity)
open Scheduler (World Activation)

/-- A returning provider with a word-array owner in a staged position
    must retain the incoming token and at least its original extent. -/
def Compatible (p : Checked) (driver : Driver σ) :=
  ∀ name q, p.findProc? name = some q → q.decl.nativeLeaf.isSome →
    ∀ args m host e after, driver q.decl args m host = .ok (some e,after) → Retains args e.slots

variable {rule : Classifier} {p : Checked} {driver : Driver σ}

theorem Compatible.localOnly (none : p.procs.all (·.decl.nativeLeaf.isNone)) : Compatible p driver := by
  intro name q found leaf
  have here := List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found)
  have missing := List.all_eq_true.mp none q here
  cases native : q.decl.nativeLeaf <;> simp_all

theorem closed : Compatible p Interleaving.Hosted.closed := by
  intro _ _ _ _ _ _ _ _ _ bad
  contradiction

private theorem reply (plan : Inspected p rule P World.nextBank (Scheduler.active p cfg policy))
    (ready : Active p need a rule) (ok : Compatible p driver)
    (move : Activity driver p cfg policy a w host t z after) (post : Each P t) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  cases move with
  | ordinary ran => exact plan ready ran post
  | waiting => exact ⟨.live ready,.same _ _⟩
  | returned site prepared resolved native delivered =>
    rename_i ps _ _ _
    have held := ok _ _ (Interleaving.Hosted.found resolved) (by simp [native]) _ _ _ _ _ delivered
    have args := (picked prepared).recover (held.trans (parents ps _)) (ready.code.calls site).1.1
    exact ⟨.live (ready.here rfl ((ready.code.edges site).1.within _) rfl rfl rfl),
      (Table.Flow.frame args.evolution).left _⟩

theorem activity_of_select (ran : Interleaving.Hosted.select driver p cfg policy launch a (w,host) = .ok (t,z,after)) :
    ∃ used, Activity driver p cfg used a w host t z after := by
  have ordinary (ran : Interleaving.Hosted.advance driver p cfg policy a (w,host) = .ok (t,z,after)) :
      ∃ used, Activity driver p cfg used a w host t z after := by
    unfold Interleaving.Hosted.advance Except.map at ran
    split at ran <;> try contradiction
    rename_i val _
    have event := val.property
    rw [Except.ok.inj ran] at event
    exact ⟨policy,event⟩
  unfold Interleaving.Hosted.select at ran
  split at ran
  · split at ran
    · unfold Except.map at ran
      split at ran <;> try contradiction
      rename_i pair took
      obtain ⟨_,_⟩ := pair
      cases ran
      exact ⟨_,.ordinary took⟩
    · exact ordinary ran
  · exact ordinary ran

theorem selectWhen (plan : ∀ policy, Inspected p rule P World.nextBank (Scheduler.active p cfg policy)) (ok : Compatible p driver) :
    Inspected p rule P (fun h : World × σ => h.1.nextBank) (Interleaving.Hosted.select driver p cfg policy launch) := by
  rintro need a ⟨w,host⟩ t ⟨z,after⟩ here ran post
  obtain ⟨used,move⟩ := activity_of_select ran
  exact reply (plan used) here ok move post

private theorem chosen (plan : Covered p) (ok : Compatible p driver) :
    Handles p (fun h : World × σ => h.1.nextBank) (Interleaving.Hosted.select driver p cfg policy launch) := by
  have allows : ∀ policy, Inspected p defaultRule (fun _ => True) World.nextBank (Scheduler.active p cfg policy) :=
    by intro policy need a z t w h ran _; exact h.advance plan ran
  intro need a z t w ready ran
  exact selectWhen allows ok ready ran each_true

theorem Admitted.hosted (h : Admitted p need t) (plan : Covered p) (ok : Compatible p driver)
    (ran : Interleaving.Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,z,after)) :
    Admitted p need u ∧ Transition t w u z := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨h,.same _ _⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,act,done⟩ := Result.bind_ok ran
    obtain ⟨control,step⟩ := h.visit (chosen plan ok) act
    obtain ⟨valid,more⟩ := ih control done
    exact ⟨valid,step.trans more⟩

theorem Tracked.hosted (h : Tracked p args t w) (ok : Compatible p driver)
    (ran : Interleaving.Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,z,after)) :
    Tracked p args u z ∧ Transition t w u z := by
  obtain ⟨control,flow⟩ := h.control.hosted h.plan ok ran
  exact ⟨h.then control flow,flow⟩

end Linked

end Vive.Core.Reference.BankLifetime
