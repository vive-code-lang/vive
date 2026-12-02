-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Receipts
import Vive.Core.Reference.Interleaving.Protocol

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

private theorem allocation {d : Proc} (seen : Scheduler.allocation? d ins = some (i,n,issue)) :
    ∃ op y, ins = .step op y n ∧ Provider.canRefuse op = true := by
  unfold Scheduler.allocation? at seen
  split at seen <;> try contradiction
  all_goals try split at seen
  all_goals cases seen <;> exact ⟨_,_,rfl,rfl⟩

private theorem machine (past : Current p policy q args frame stack)
    (seen : frame.proc.code[frame.pc]? = some ins) (ok : ordinary ins = true)
    (step : Machine.advance p policy frame stack m = .ok next) :
    match next with
    | .next f ks _ => Current p policy q args f ks
    | .stop (.returned tag s) _ => Returned p policy q args s tag
    | .stop (.fault _) _ => False := by
  have valid := Provider.Step.valid (oracle := Provider.closed (σ := Unit))
    (supplied := Supply p) (by intros _ _ _ _ _ _ _ _ _ _ h; contradiction)
    past (.ordinary (host := ()) step)
  cases next with
  | next => exact valid
  | stop stop _ =>
    cases stop with
    | returned => exact valid
    | fault =>
      cases stack <;> cases InstructionStep.observed step with
      | fault call => cases seen.symm.trans call; contradiction

private theorem ordinary_step {a : Activation} (input : Began source p names q args)
    (before : Current p policy q args a.frame a.stack) (site : a.frame.proc.code[a.frame.pc]? = some op)
    (ordinary : ordinary op = true) (ran : Scheduler.active p cfg policy a w = .ok (after,v)) :
    Forest source p names policy q args after ∧ Action p policy w.memory (.active a) after v.memory := by
  unfold Scheduler.active at ran
  dsimp only at ran
  rw [hit site] at ran
  split at ran <;> try contradiction
  unfold Scheduler.advanceFrame at ran
  dsimp only at ran
  rw [hit site] at ran
  cases get : Scheduler.allocation? a.frame.proc.decl op <;> simp only [get] at ran
  case' some pair =>
    obtain ⟨i,n,issue⟩ := pair
    obtain ⟨act,y,rfl,eligible⟩ := allocation get
    split at ran
    · cases ran
      obtain ⟨_,stack,history⟩ := before
      exact ⟨.active input ⟨_,stack,.denied history site eligible⟩,.denied site eligible⟩
  all_goals
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨next,step,observe⟩ := Result.bind_ok ran
    have valid := machine before site ordinary step
    cases next with
    | stop stop mem =>
      cases observe
      cases stop <;> first | contradiction | exact ⟨.done input valid,.stop step⟩
    | next f stack mem =>
      simp only [bind,Except.bind,pure,Except.pure] at observe
      repeat' first | cases observe; exact ⟨.active input valid,.advance step⟩ | split at observe <;> try contradiction

private theorem fork_step {a : Activation} (input : Began source p names q args) (safe : Control p names)
    (before : Current p policy q args a.frame a.stack)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart yes no))
    (ran : Scheduler.active p cfg policy a w = .ok (after,v)) : Forest source p names policy q args after ∧ Action p policy w.memory (.active a) after v.memory := by
  by_cases allowed : launches policy a = true
  rotate_left
  · have deny : (!policy.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) = true := by
      simpa [launches,← Bool.not_or] using allowed
    simp [Scheduler.active,hit site,deny,pure,Except.pure] at ran
    obtain ⟨rfl,rfl⟩ := ran
    obtain ⟨start,parents,path⟩ := before
    exact ⟨.active input ⟨start,parents,.denied path site rfl⟩,.denied site rfl⟩
  · have start : (!policy.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) = false := by
      simpa [launches,← Bool.not_or] using allowed
    simp only [Scheduler.active,hit site,start,Bool.false_eq_true,if_false] at ran
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨fork,ok,more⟩ := Result.bind_ok ran
    obtain ⟨left,takeL,more⟩ := Result.bind_ok more
    obtain ⟨right,takeR,more⟩ := Result.bind_ok more
    obtain ⟨lp,foundL,putL⟩ := Result.bind_ok takeL
    obtain ⟨rp,foundR,putR⟩ := Result.bind_ok takeR
    cases putL; cases putR
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok more
    cases done
    obtain ⟨l,r⟩ := input.dispatch safe before ok foundL foundR
    exact ⟨.joining input before ok allowed foundL foundR (.active l ⟨_,.root,.entry⟩) (.active r ⟨_,.root,.entry⟩),
      .launch ok foundL foundR⟩

private def request {a : Activation} (input : Began source p names q args) (safe : Control p names)
    (before : Current p policy q args a.frame a.stack)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (actual,parents)))
    (resolved : Machine.findProc p name = .ok child) (leaf : child.decl.nativeLeaf = some native) : Request p a := by
  have links := (input.current safe before).1.calls site (found resolved)
  have valid := (safe.body ⟨name,links.1,found resolved⟩).1 (by simp [leaf])
  exact { name,types := ts,xs,ws,yes := y,no := n,site,callee := child,found := resolved,
          leaf := native,native := leaf,actual,parents,prepared,
          typed := input.prepare before site resolved prepared,
          abi := valid.1
          checked := by cases h : Foreign.checkShape child.decl p.records <;> simp_all [Except.isOk,Except.toBool]
          routed := links.2.2 (by simp [leaf])
          bounds := by simpa only [(input.frame before).1.1] using links.2.1 }

theorem Activity.progress (acted : Activity driver p cfg policy a w host next v after)
    (input : Began source p names q args) (safe : Control p names) (answers : Respondent p names driver)
    (before : Current p policy q args a.frame a.stack) :
    Forest source p names policy q args next ∧ Event driver p cfg policy (.active a) w host next v after := by
  obtain ⟨body,inside⟩ := input.current safe before
  cases acted with
  | ordinary ran =>
    have move : Scheduler.step p cfg policy 0 w (.active a) = .ok (next,v) := ran
    apply And.imp_right (Event.ordinary (policy := policy) (admit := policy.admitParallel) move)
    have here := getElem?_pos a.frame.proc.code a.frame.pc inside
    rcases (body.instruction here).2.2 with plain|special
    · exact ordinary_step input before here plain ran
    unfold Hosted.special at special
    split at special <;> try contradiction
    · rename_i eq; rw [eq] at here
      exact fork_step input safe before here ran
    · rename_i eq; rw [eq] at here
      simp only [Scheduler.active,hit here,pure,Except.pure] at ran
      cases ran
      obtain ⟨_,saved,path⟩ := before
      exact ⟨.active input ⟨_,saved,.scheduled path here .choice⟩,.scheduled here .choice (.same (by simp)) (by simp)⟩
    · rename_i eq; rw [eq] at here
      simp only [Scheduler.active,hit here] at ran
      cases protocol_step ran with
      | wait => exact ⟨.active input before,.same⟩
      | advance action =>
        obtain ⟨_,saved,path⟩ := before
        exact ⟨.active input ⟨_,saved,.scheduled path here action⟩,.scheduled here action (.same (by simp)) (by simp)⟩
    · rename_i eq; rw [eq] at here
      simp only [Scheduler.active,hit here] at ran
      cases bank_step ran with
      | advance action effects views =>
        obtain ⟨_,saved,path⟩ := before
        exact ⟨.active input ⟨_,saved,.scheduled path here action⟩,
          .scheduled here action effects (by rintro _ eq; cases eq; exact views)⟩
  | waiting site prepared target leaf paused =>
    exact ⟨.active input before,.wait (request input safe before site prepared target leaf) paused⟩
  | returned site prepared target leaf reply =>
    let r := request input safe before site prepared target leaf
    have member := (body.calls site (found target)).1
    have native := Option.isSome_iff_exists.mpr ⟨_,leaf⟩
    have handled : Receipt driver r _ _ _ _ :=
      ⟨reply,answers _ member _ (found target) native _ _ _ _ _ reply r.typed⟩
    refine ⟨.active input ?_,.call handled⟩
    obtain ⟨_,saved,path⟩ := before
    exact ⟨_,saved,.native path site prepared (procedure target) leaf handled.supplied⟩

end Vive.Core.Reference.Interleaving.Hosted
