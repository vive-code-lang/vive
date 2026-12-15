-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.JoinStep
import Vive.Core.Reference.Interleaving.SelectStep
import Vive.Core.Reference.FrameOccupancy.Arena.Worker
import Vive.Core.Reference.FrameOccupancy.Arena.OperandRules

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving
open Scheduler (Activation Task World)

variable {c : Certificate src p entry}

structure Active (c : Certificate src p entry) (policy : RunPolicy) (q : CheckedProc) (s : Slots) (a : Activation)
    (supply : Provider.Supply := Hosted.Supply p) : Prop where
  start : Began c q s
  now : Current c q s a.frame a.stack
  past : Provider.Current p policy supply q (entrySlots q s) a.frame a.stack

theorem Certificate.began (c : Certificate src p entry)
    (typed : FrameOccupancy.Composition.Inputs p.records c.root.decl args) : Began c c.root args :=
  ⟨⟨_,c.included,c.resolved⟩,by simpa using c.local_,typed⟩

theorem Began.active (h : Began c q s) :
    Active c policy q s {frame := Machine.frame q s,held,banks} supply :=
  ⟨h,h.enter,⟨_,.root,.entry⟩⟩

def Registered (c : Certificate src p entry) (q : CheckedProc) :=
  Hosted.Registered p c.names q ∧ q.decl.nativeLeaf.isNone

theorem Certificate.registered (c : Certificate src p entry) : Registered c c.root :=
  ⟨⟨_,c.included,c.resolved⟩,c.local_⟩

theorem Began.registered (h : Began c q s) : Registered c q :=
  ⟨h.proc,by simpa using h.body⟩

theorem Began.reached (start : Began c root args) (safe : Hosted.Control p c.names)
    (ks : Provider.SavedPath p policy supply root init q first stack) : Registered c q :=
  ⟨Hosted.stays safe start.proc ks,by simpa using Hosted.plain start.body ks⟩

theorem Active.registered (h : Active c policy q args a supply) (safe : Hosted.Control p c.names) :
    Registered c a.frame.proc :=
  let ⟨_,saved,_⟩ := h.past
  h.start.reached safe saved

theorem Active.root (h : Active c policy q args a supply) (empty_ : a.stack = []) : a.frame.proc = q := by
  obtain ⟨_,history,_⟩ := h.past
  rw [empty_] at history
  generalize a.frame.proc = proc at history ⊢
  cases history; rfl

namespace OperandRules.Valid
variable {rule : OperandRules p}

theorem locals (all : rule.Valid c) (here : Registered c q) : Linear.Local p.records q.decl :=
  let ⟨_,_,ok⟩ := (all _ here.1).1 here.2
  ok.1

theorem site (all : rule.Valid c) (here : Registered c q) (ins : q.code[i]? = some op) :
    rule.connected q i op := by
  obtain ⟨_,_,ok⟩ := (all _ here.1).1 here.2
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp ins
  exact (ok.2 ⟨_,inside⟩).1

/-- Tie the validated operands to the row reached by the active machine. -/
theorem safe (all : rule.Valid c) (control : Hosted.Control p c.names) (h : Active c policy q s a supply)
    (site : a.frame.proc.code[a.frame.pc]? = some ins) :
    ∃ args row, FrameOccupancy.Composition.Matches p.records args row a.frame.slots ∧
      rule.safe a.frame.proc a.frame.pc row ins := by
  obtain ⟨registered_,plain⟩ := h.registered control
  obtain ⟨_,flow,ok⟩ := (all _ registered_).1 plain
  obtain ⟨args,⟨rows,info,point⟩,_⟩ := h.now
  cases Except.ok.inj (flow.symm.trans info.flow)
  obtain ⟨bound,found⟩ := Array.getElem?_eq_some_iff.mp site
  have known := (ok.2 ⟨_,bound⟩).2 (point.matched.realizes.size_eq.trans point.width)
  exact ⟨_,_,point.matched,by simpa [found] using known⟩

end OperandRules.Valid

theorem Active.body (h : Active c policy q s a supply) (safe : Hosted.Control p c.names) :
    Hosted.Admitted p c.names a.frame.proc ∧ a.frame.pc < a.frame.proc.code.size := by
  obtain ⟨_,saved,path⟩ := h.past
  have body := safe.body (Hosted.stays safe h.start.proc saved)
  exact ⟨body,Hosted.currentPC body (Hosted.plain h.start.body saved) path⟩

theorem Active.callerWidth (h : Active c policy q s a supply) (stack : a.stack = k::ks) :
    k.caller.slots.size = k.caller.proc.decl.slots.length := by
  obtain ⟨_,entered,room,_⟩ := (h.now.typed h.start.valid).2 k (by simp [stack])
  exact room.trans entered.1

theorem Active.noFault (h : Active c policy q s a supply) (safe : Hosted.Control p c.names)
    (step : Provider.Step p policy oracle a.frame a.stack m host (.stop (.fault why) n) final) : False := by
  have clean := (h.body safe).1.ordinary a.frame.pc
  cases step with
  | foreign call => cases call
  | ordinary raw =>
    cases ks : a.stack <;> rw [ks] at raw <;> cases InstructionStep.observed raw with
    | fault site => exact clean site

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
  cases Hosted.select_step ran with
  | refused site optional _ =>
    exact .ordinary (tick := 0) (Hosted.refusedFork (policy := policy) site optional) (.denied site rfl)
  | advanced _ event =>
    obtain ⟨known,inside⟩ := h.body safe
    apply event.event safe answers known inside (h.now.typed h.start.valid).1.1
    intro _ _ _ _ _ _ _ _ _ site target prep
    obtain ⟨_,now,_⟩ := h.now
    exact (now.called site target prep).2.1.typed

/-- Project the instruction selected in the real worker tree. -/
theorem Forest.event (live : Forest c policy q args t) (safe : Hosted.Control p c.names)
    (answers : Hosted.Respondent p c.names driver)
    (ran : Hosted.step driver p cfg policy tick (w,host) t allow = .ok (next,v,after)) :
    Hosted.Event driver p cfg policy t w host next v after := by
  induction live generalizing tick next v after with
  | done => cases ran; exact .ordinary (tick := tick) (admit := policy.admitParallel) rfl .same
  | active here => exact here.selected safe answers ran
  | joining _ _ _ _ left right il ir =>
    cases join_step ran with
    | faultLeft => cases left
    | faultRight => cases right
    | joined grants =>
      exact .ordinary (tick := tick) (admit := policy.admitParallel) (JoinStep.runs (.joined grants)) .joined
    | left _ step => exact .left (il step)
    | right _ step => exact .right (ir step)

end Vive.Core.Reference.Ownership.Arena
