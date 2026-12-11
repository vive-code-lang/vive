-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.SelectStep
import Vive.Core.Reference.Interleaving.HostReader
import Vive.Core.Reference.Interleaving.HostStep
import Vive.Core.Reference.Interleaving.Execution

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

theorem selected (input : Began source p names q args) (safe : Control p names mode)
    (answers : Respondent p names driver) (before : Current p policy q args a.frame a.stack)
    (ready : a.frame.proc.code[a.frame.pc]? ≠ some .fault)
    (ran : select driver p cfg policy allow a (w,host) = .ok (next,v,after)) :
    Forest source p names policy q args next ∧ Event driver p cfg policy (.active a) w host next v after := by
  cases select_step ran with
  | refused site optional _ =>
    have move := refusedFork (p := p) (cfg := cfg) (policy := policy) (w := w) site optional
    obtain ⟨_,saved,path⟩ := before
    exact ⟨.active input ⟨_,saved,.denied path site rfl⟩,.ordinary (tick := 0) move (.denied site rfl)⟩
  | advanced _ event => exact event.progress input safe answers before ready

def Ready : Task → Prop
  | .active a => a.frame.proc.code[a.frame.pc]? ≠ some .fault
  | .joining _ _ _ left right => Ready left ∧ Ready right
  | .returned .. => True

theorem Forest.registered (live : Forest src p names policy q args t) : Registered p names q := by
  cases live with
  | done input _ | active input _ | joining input _ _ _ _ _ _ _ => exact input.registered

theorem Forest.ready (live : Forest src p names policy q args t)
    (strict : Control p workers) (input : Registered p workers q) : Ready t := by
  induction live with
  | done => trivial
  | active _ here =>
    exact (strict.body (stays strict input here.choose_spec.1)).ordinary _
  | joining _ here site _ lf rf _ _ il ir =>
    have parent := strict.body (stays strict input here.choose_spec.1)
    obtain ⟨_,_,⟨_,left⟩,⟨_,right,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
    exact ⟨il ⟨_,(parent.calls left (found lf)).1,found lf⟩, ir ⟨_,(parent.calls right (found rf)).1,found rf⟩⟩

/-- Each selected worker uses the same shared world. Its history may
    observe a different memory at every step; there is no serialisation
    premise. Joining consumes the actual exit frames of both workers. -/
theorem Forest.advance (live : Forest source p names policy q args t) (safe : Control p names mode)
    (answers : Respondent p names driver)
    (ready : Ready t) (ran : Hosted.step driver p cfg policy tick (w,host) t allow = .ok (next,v,after)) :
    Forest source p names policy q args next ∧ Event driver p cfg policy t w host next v after := by
  induction live generalizing tick next v after with
  | done input path =>
    cases ran
    exact ⟨.done input path,.ordinary (tick := tick) (admit := policy.admitParallel) rfl .same⟩
  | active input before => exact selected input safe answers before ready ran
  | joining input past site allow lf rf left right il ir =>
    rw [Hosted.step,Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases left
    · cases right
    · obtain ⟨held,joined,done⟩ := Result.bind_ok ran
      cases done
      cases left with
      | done _ left =>
        cases right with
        | done _ right =>
          obtain ⟨_,parents,path⟩ := past
          refine ⟨.active input ⟨_,parents,rejoined site path lf rf left right⟩,.ordinary (tick := tick) (admit := policy.admitParallel) ?_ .joined⟩
          simp [Scheduler.step,Scheduler.visit,joined,bind,Except.bind,pure,Except.pure]
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨t,v,h⟩,next,done⟩ := Result.bind_ok ran
        cases done
        first
        | obtain ⟨state,event⟩ := il ready.1 next
          exact ⟨.joining input past site allow lf rf state right,.left event⟩
        | obtain ⟨state,event⟩ := ir ready.2 next
          exact ⟨.joining input past site allow lf rf left state,.right event⟩

theorem Forest.step (live : Forest source p names policy q args t) (safe : Control p names)
    (answers : Respondent p names driver)
    (ran : Hosted.step driver p cfg policy tick (w,host) t allow = .ok (next,v,after)) :
    Forest source p names policy q args next ∧ Event driver p cfg policy t w host next v after :=
  live.advance safe answers (live.ready safe live.registered) ran

theorem Forest.run (live : Forest source p names policy q args t) (safe : Control p names)
    (answers : Respondent p names driver)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (u,v,after)) :
    Forest source p names policy q args u ∧ Trace driver p cfg policy t w host u v after := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨live,.empty⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,step,rest⟩ := Result.bind_ok ran
    obtain ⟨next,event⟩ := live.step safe answers step
    obtain ⟨last,trace⟩ := ih next rest
    exact ⟨last,.step event trace⟩

theorem prefixes {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Forest source p c.frame.names policy c.proc args t ∧
      Trace driver p cfg policy (Execution.start c.proc args banks) w host t v next := by
  have start : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  exact Forest.run (.active start ⟨_,.root,.entry⟩) c.control answers ran

end Vive.Core.Reference.Interleaving.Hosted
