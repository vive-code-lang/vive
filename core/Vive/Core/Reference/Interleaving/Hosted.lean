-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostStep
import Vive.Core.Reference.Interleaving.Execution

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

/-- Each selected worker uses the same shared world. Its history may
    observe a different memory at every step; there is no serialisation
    premise. Joining consumes the actual exit frames of both workers. -/
theorem Forest.step (live : Forest source p names policy q args t) (safe : Control p names)
    (answers : Respondent p names driver)
    (ran : Hosted.step driver p cfg policy tick (w,host) t = .ok (next,v,after)) :
    Forest source p names policy q args next ∧ Event driver p cfg policy t w host next v after := by
  induction live generalizing tick next v after with
  | done input path =>
    cases ran
    exact ⟨.done input path,.ordinary (tick := tick) rfl⟩
  | active input before =>
    change (observe _ _ _ _ _ _ _).map _ = _ at ran
    unfold Except.map at ran
    split at ran <;> try contradiction
    rename_i r _
    have event := r.property
    rw [Except.ok.inj ran] at event
    exact event.progress input safe answers before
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
          refine ⟨.active input ⟨_,parents,rejoined site allow path lf rf left right⟩,.ordinary (tick := tick) ?_⟩
          simp [Scheduler.step,Scheduler.visit,joined,bind,Except.bind,pure,Except.pure]
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨t,v,h⟩,next,done⟩ := Result.bind_ok ran
        cases done
        first
        | obtain ⟨state,event⟩ := il next
          exact ⟨.joining input past site allow lf rf state right,.left event⟩
        | obtain ⟨state,event⟩ := ir next
          exact ⟨.joining input past site allow lf rf left state,.right event⟩

theorem Forest.run (live : Forest source p names policy q args t) (safe : Control p names)
    (answers : Respondent p names driver)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks = .ok (u,v,after)) :
    Forest source p names policy q args u ∧ Trace driver p cfg policy t w host u v after := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨live,.empty⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,step,rest⟩ := Result.bind_ok ran
    obtain ⟨next,event⟩ := live.step safe answers step
    obtain ⟨last,trace⟩ := ih next rest
    exact ⟨last,.step event trace⟩

structure Certificate (source : Program) (p : Checked) (name : String) where
  proc : CheckedProc
  resolved : p.findProc? name = some proc
  ordinary : proc.decl.nativeLeaf.isSome = false
  frame : Composition.Certificate source p name true
  control : Control p frame.names

private def boundary (ins : Instr) : String :=
  match ins with
  | .step (.call name ..) .. => s!"call to '{name}' lacks a verified placement for its operands"
  | .step .joinStart .. => "scheduler history requires a conditional launch"
  | .step (.bank ..) .. | .step (.protocol ..) .. | .step .choice .. => "scheduler-only primitive"
  | .fault => "explicit fault unwinding"
  | _ => "instruction can leave the procedure"

def check (frame : Composition.Certificate source p name true) : Except Failure (Certificate source p name) := do
  match resolved : p.findProc? name with
  | none => throw ⟨name,none,"missing entry"⟩
  | some q =>
    if plain : q.decl.nativeLeaf.isSome = false then
      if safe : Control p frame.names then return ⟨q,resolved,plain,frame,safe⟩
      for child in frame.names do
        let some f := p.findProc? child | throw ⟨child,none,"missing callee"⟩
        if decide (Admitted p frame.names f) then continue
        if f.decl.nativeLeaf.isSome then
          if let .error why := Foreign.checkShape f.decl p.records then throw ⟨child,none,why⟩
          throw ⟨child,none,"provider requires a callback or changes a scoped declaration"⟩
        for pc in [:f.code.size] do
          if !supported p frame.names f pc then throw ⟨child,some pc,boundary f.code[pc]!⟩
        throw ⟨child,none,"missing worker body"⟩
      throw ⟨name,none,"unresolved worker graph"⟩
    throw ⟨name,none,"entry is a native provider"⟩

def certify (source : Program) (p : Checked) (name : String) : Except Failure (Certificate source p name) := do
  check (← Composition.certifySupplied source p name)

theorem prefixes {c : Certificate source p name} (typed : Composition.Inputs p.records c.proc.decl args)
    (answers : Respondent p c.frame.names driver)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks = .ok (t,v,next)) :
    Forest source p c.frame.names policy c.proc args t ∧
      Trace driver p cfg policy (Execution.start c.proc args banks) w host t v next := by
  have start : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  exact Forest.run (.active start ⟨_,.root,.entry⟩) c.control answers ran

end Vive.Core.Reference.Interleaving.Hosted
