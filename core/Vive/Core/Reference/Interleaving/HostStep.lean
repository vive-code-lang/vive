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

private def Preserved (p : Checked) (names : List String) (policy : RunPolicy) (a : Activation) (next : Task) :=
  ∀ {source q args}, Began source p names q args → Current p policy q args a.frame a.stack →
    Forest source p names policy q args next

private theorem machine (past : Current p policy q args frame stack)
    (step : Machine.advance p policy frame stack m = .ok next) :
    match next with
    | .next f ks _ => Current p policy q args f ks
    | .stop (.returned tag s) _ => Returned p policy q args s tag
    | .stop (.fault _) _ => True := by
  have valid := Provider.Step.valid (oracle := Provider.closed (σ := Unit))
    (supplied := Supply p) (by intros _ _ _ _ _ _ _ _ _ _ h; contradiction)
    past (.ordinary (host := ()) step)
  cases next with
  | next => exact valid
  | stop stop _ => cases stop <;> first | exact valid | trivial

private theorem noFault (site : frame.proc.code[frame.pc]? = some op) (plain : ordinary op)
    (ran : Machine.advance p policy frame stack m = .ok (.stop (.fault slots) n)) : False := by
  cases stack <;> cases InstructionStep.observed ran with
  | fault got => cases site.symm.trans got; contradiction

private theorem denied {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (eligible : Provider.canRefuse op = true) :
    Preserved p names policy a (.active {a with frame := {a.frame with pc := n}}) := by
  rintro _ _ _ input ⟨_,stack,path⟩
  exact .active input ⟨_,stack,.denied path site eligible⟩

private theorem observed {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (effect : Provider.Observed a.frame.proc.decl op a.frame.slots tag slots) :
    Preserved p names policy a (.active {a with frame := {a.frame with pc := if tag then y else n,slots},held,banks}) := by
  rintro _ _ _ input ⟨_,stack,path⟩
  exact .active input ⟨_,stack,.scheduled path site effect⟩

private theorem ordinary_step {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some op)
    (ordinary : ordinary op = true) (ran : Scheduler.active p cfg policy a w = .ok (after,v)) :
    Preserved p names policy a after ∧ Action p policy w.memory (.active a) after v.memory := by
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
      exact ⟨denied site eligible,.denied site eligible⟩
  all_goals
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨next,step,observe⟩ := Result.bind_ok ran
    cases next with
    | stop stop mem =>
      cases observe
      cases stop with
      | fault => exact (noFault site ordinary step).elim
      | returned => exact ⟨fun input before => .done input (machine before step),.stop step⟩
    | next f stack mem =>
      simp only [bind,Except.bind,pure,Except.pure] at observe
      repeat' first
        | cases observe; exact ⟨fun input before => .active input (machine before step),.advance step⟩
        | split at observe <;> try contradiction

/-- Identify the actual transition of a worker at an ordinary instruction. -/
theorem ordinary_action {a : Activation} (site : a.frame.proc.code[a.frame.pc]? = some op) (plain : ordinary op)
    (ran : Scheduler.active p cfg policy a w = .ok (after,v)) : Action p policy w.memory (.active a) after v.memory :=
  (ordinary_step (names := []) site plain ran).2

private theorem fork_step {a : Activation} (safe : Control p names mode)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart yes no))
    (ran : Scheduler.active p cfg policy a w = .ok (after,v)) : Preserved p names policy a after ∧ Action p policy w.memory (.active a) after v.memory := by
  by_cases allowed : launches policy a = true
  rotate_left
  · have deny : (!policy.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) = true := by
      simpa [launches,← Bool.not_or] using allowed
    simp [Scheduler.active,hit site,deny,pure,Except.pure] at ran
    obtain ⟨rfl,rfl⟩ := ran
    exact ⟨denied site rfl,.denied site rfl⟩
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
    refine ⟨?_,.launch ok foundL foundR⟩
    intro _ _ _ input before
    obtain ⟨l,r⟩ := input.dispatch safe before ok foundL foundR
    exact .joining input before ok allowed foundL foundR (.active l ⟨_,.root,.entry⟩) (.active r ⟨_,.root,.entry⟩)

def Prepared (p : Checked) (a : Activation) :=
  ∀ {name ts xs ws y n child actual parents}, a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n) →
    Machine.findProc p name = .ok child → prepareCall a.frame.slots xs ws = .ok (some (actual,parents)) →
    Composition.Inputs p.records child.decl actual

/-- Construct the provider request at an admitted call site. -/
def requestAt {a : Activation} (safe : Control p names mode) (body : Admitted p names a.frame.proc mode)
    (width : a.frame.slots.size = a.frame.proc.decl.slots.length) (typed : Prepared p a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (actual,parents)))
    (resolved : Machine.findProc p name = .ok child) (leaf : child.decl.nativeLeaf = some native) : Request p a := by
  have links := body.calls site (found resolved)
  have valid := (safe.body ⟨name,links.1,found resolved⟩).1 (by simp [leaf])
  exact { name,types := ts,xs,ws,yes := y,no := n,site,callee := child,found := resolved,
          leaf := native,native := leaf,actual,parents,prepared,
          typed := typed site resolved prepared,
          abi := valid.1
          checked := by cases h : Foreign.checkShape child.decl p.records <;> simp_all [Except.isOk,Except.toBool]
          routed := links.2.2 (by simp [leaf])
          bounds := by simpa only [width] using links.2.1 }

private theorem Activity.checked (acted : Activity driver p cfg policy a w host next v after)
    (safe : Control p names mode) (answers : Respondent p names driver)
    (body : Admitted p names a.frame.proc mode) (inside : a.frame.pc < a.frame.proc.code.size)
    (width : a.frame.slots.size = a.frame.proc.decl.slots.length) (typed : Prepared p a)
    (ready : a.frame.proc.code[a.frame.pc]? ≠ some .fault) :
    Preserved p names policy a next ∧ Event driver p cfg policy (.active a) w host next v after := by
  cases acted with
  | ordinary ran =>
    have move : Scheduler.step p cfg policy 0 w (.active a) = .ok (next,v) := ran
    apply And.imp_right (Event.ordinary (policy := policy) (admit := policy.admitParallel) move)
    have here := getElem?_pos a.frame.proc.code a.frame.pc inside
    have ok := (body.classify here).2.2.resolve_right (by
      rintro ⟨_,eq⟩; rw [eq] at here; exact ready here)
    rcases ok with plain|special
    · exact ordinary_step here plain ran
    unfold Hosted.special at special
    split at special <;> try contradiction
    · rename_i eq; rw [eq] at here
      exact fork_step safe here ran
    · rename_i eq; rw [eq] at here
      simp only [Scheduler.active,hit here,pure,Except.pure] at ran
      cases ran
      exact ⟨observed here .choice,.scheduled here .choice (.same (by simp)) (by simp)⟩
    · rename_i eq; rw [eq] at here
      simp only [Scheduler.active,hit here] at ran
      cases protocol_step ran with
      | wait => exact ⟨fun input before => .active input before,.same⟩
      | advance action =>
        exact ⟨observed here action,.scheduled here action (.same (by simp)) (by simp)⟩
    · rename_i eq; rw [eq] at here
      simp only [Scheduler.active,hit here] at ran
      cases bank_step ran with
      | advance action effects views =>
        exact ⟨observed here action,
          .scheduled here action effects (by rintro _ eq; cases eq; exact views)⟩
  | waiting site prepared target leaf paused =>
    exact ⟨fun input before => .active input before,.wait (requestAt safe body width typed site prepared target leaf) paused⟩
  | returned site prepared target leaf reply =>
    let r := requestAt safe body width typed site prepared target leaf
    have member := (body.calls site (found target)).1
    have native := Option.isSome_iff_exists.mpr ⟨_,leaf⟩
    have handled : Receipt driver r _ _ _ _ :=
      ⟨reply,answers _ member _ (found target) native _ _ _ _ _ reply r.typed⟩
    refine ⟨?_,.call handled⟩
    intro _ _ _ input before
    refine .active input ?_
    obtain ⟨_,saved,path⟩ := before
    exact ⟨_,saved,.native path site prepared (procedure target) leaf handled.supplied⟩

theorem Activity.event (acted : Activity driver p cfg policy a w host next v after)
    (safe : Control p names) (answers : Respondent p names driver)
    (body : Admitted p names a.frame.proc) (inside : a.frame.pc < a.frame.proc.code.size)
    (width : a.frame.slots.size = a.frame.proc.decl.slots.length) (typed : Prepared p a) :
    Event driver p cfg policy (.active a) w host next v after :=
  (acted.checked safe answers body inside width typed (body.ordinary _)).2

theorem Activity.progress (acted : Activity driver p cfg policy a w host next v after)
    (input : Began source p names q args) (safe : Control p names mode) (answers : Respondent p names driver)
    (before : Current p policy q args a.frame a.stack) (ready : a.frame.proc.code[a.frame.pc]? ≠ some .fault) :
    Forest source p names policy q args next ∧ Event driver p cfg policy (.active a) w host next v after := by
  obtain ⟨body,inside⟩ := input.current safe before
  obtain ⟨preserved,event⟩ := acted.checked safe answers body inside (input.frame before).1.1
    (fun site target prepared => input.prepare before site target prepared) ready
  exact ⟨preserved input before,event⟩

end Vive.Core.Reference.Interleaving.Hosted
