-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Worker

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving
open Scheduler (Activation Task World)

variable {c : Certificate src p entry}

structure Active (c : Certificate src p entry) (policy : RunPolicy) (q : CheckedProc) (s : Slots) (a : Activation)
    (supply : Provider.Supply := Hosted.Supply p) : Prop where
  start : Began c q s
  now : Current c q s a.frame a.stack
  past : Provider.Current p policy supply q (entrySlots q s) a.frame a.stack

theorem Active.body (h : Active c policy q s a supply) (safe : Hosted.Control p c.names) :
    Hosted.Admitted p c.names a.frame.proc ∧ a.frame.pc < a.frame.proc.code.size := by
  obtain ⟨_,saved,path⟩ := h.past
  have body := safe.body (Hosted.stays safe h.start.proc saved)
  exact ⟨body,Hosted.currentPC body (Hosted.plain h.start.body saved) path⟩

theorem Active.bounds (h : Active c policy q s a supply) (safe : Hosted.Control p c.names)
    (site : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (lf : Machine.findProc p gate.left.name = .ok left) (rf : Machine.findProc p gate.right.name = .ok right) :
    ∀ i ∈ gate.left.slots ++ gate.right.slots, i < a.frame.slots.size := by
  obtain ⟨_,_,⟨_,l⟩,⟨_,r,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  rw [(h.now.typed h.start.valid).1.1]
  intro i member
  rcases List.mem_append.mp member with which|which
  · exact ((h.body safe).1.calls l (Hosted.found lf)).2.1 i which
  · exact ((h.body safe).1.calls r (Hosted.found rf)).2.1 i which

inductive Forest (c : Certificate src p entry) (policy : RunPolicy) : CheckedProc → Slots → Task → Prop
  | active (here : Active c policy q args a) : Forest c policy q args (.active a)
  | done (start : Began c q args) (exit : Exit p q args ok slots) (past : Hosted.Returned p policy q args slots ok) :
      Forest c policy q args (.returned (.returned ok slots) held banks)
  | joining (here : Active c policy q args a) (site : Parallel.site a.frame.proc a.frame.pc = .ok fork)
      (lf : Machine.findProc p fork.left.name = .ok lp) (rf : Machine.findProc p fork.right.name = .ok rp)
      (left : Forest c policy lp (gather a.frame.slots fork.left) l)
      (right : Forest c policy rp (gather a.frame.slots fork.right) r) :
      Forest c policy q args (.joining (suspend a fork) fork cut l r)

theorem Forest.inventory (h : Forest c policy q args t) : Hosted.Inventory src p q args t := by
  induction h with
  | active now => obtain ⟨f,ks⟩ := now.now.typed now.start.valid; exact .active f ks
  | done _ exit => exact .done exit.2
  | joining h _ _ _ _ _ l r =>
    obtain ⟨f,ks⟩ := h.now.typed h.start.valid
    exact .joining (f.park _) ks l r

theorem Active.selected (h : Active c policy q args a) (safe : Hosted.Control p c.names)
    (answers : Hosted.Respondent p c.names driver)
    (ran : Hosted.select driver p cfg policy allow a (w,host) = .ok (next,v,after)) :
    Hosted.Event driver p cfg policy (.active a) w host next v after := by
  have ordinary (run : Hosted.advance driver p cfg policy a (w,host) = .ok (next,v,after)) :
      Hosted.Event driver p cfg policy (.active a) w host next v after := by
    change (Hosted.observe _ _ _ _ _ _ _).map _ = _ at run
    unfold Except.map at run
    split at run <;> try contradiction
    rename_i r _
    have event := r.property
    rw [Except.ok.inj run] at event
    obtain ⟨known,inside⟩ := h.body safe
    apply event.event safe answers known inside (h.now.typed h.start.valid).1.1
    intro _ _ _ _ _ _ _ _ _ site target prep
    obtain ⟨_,now,_⟩ := h.now
    exact (now.called site target prep).2.1.typed
  unfold Hosted.select at ran
  split at ran
  · rename_i y n site
    split at ran
    rotate_left
    · exact ordinary ran
    rename_i denied
    simp only [Bool.true_and,Bool.and_eq_true,Bool.not_eq_true'] at denied
    obtain ⟨conditional,_⟩ := denied
    have move : Scheduler.step p cfg {policy with admitParallel := false} 0 w (.active a) =
        .ok (.active {a with frame := {a.frame with pc := n}},w) := by
      simp [Scheduler.step,Scheduler.visit,Scheduler.active,hit site,conditional,pure,Except.pure]
    change (Scheduler.step p cfg {policy with admitParallel := false} 0 w (.active a)).map _ = _ at ran
    rw [move] at ran
    cases ran
    exact .ordinary move (.denied site rfl)
  · exact ordinary ran

/-- Project the instruction selected in the real worker tree. -/
theorem Forest.event (live : Forest c policy q args t) (safe : Hosted.Control p c.names)
    (answers : Hosted.Respondent p c.names driver)
    (ran : Hosted.step driver p cfg policy tick (w,host) t allow = .ok (next,v,after)) :
    Hosted.Event driver p cfg policy t w host next v after := by
  induction live generalizing tick next v after with
  | done => cases ran; exact .ordinary (tick := tick) (admit := policy.admitParallel) rfl .same
  | active here => exact here.selected safe answers ran
  | joining _ _ _ _ left right il ir =>
    rw [Hosted.step,Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases left
    · cases right
    · obtain ⟨held,joined,done⟩ := Result.bind_ok ran
      cases done
      exact .ordinary (tick := tick) (admit := policy.admitParallel)
        (by simp [Scheduler.step,Scheduler.visit,joined,bind,Except.bind,pure,Except.pure]) .joined
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨_,_,_⟩,step,done⟩ := Result.bind_ok ran
        cases done
        first | exact .left (il step) | exact .right (ir step)

end Vive.Core.Reference.Ownership.Arena
