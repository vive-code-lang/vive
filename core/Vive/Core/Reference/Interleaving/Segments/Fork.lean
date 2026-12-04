-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Reader

/-! Read a conditional fork and its two independently captured argument frames. The evidence covers the actual split, caller suspension, launch refusal and joined continuation, preserving the caller’s original stack and the reference memory. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Library.Adapter (Env Template)
open Scheduler (Activation World)
variable {p : Checked} {W V : Type} {c : Cursor p W V} {e : Env W V} {a : Activation}

structure Fork (c : Cursor p W V) where
  site : Parallel.Site
  located : Parallel.site c.current.ref_.body c.current.pc = .ok site
  left : ProcRef p
  right : ProcRef p
  lf : left.val = site.left.name
  rf : right.val = site.right.name
  lv : VacantLocals left.body left.body.decl.locals.length
  rv : VacantLocals right.body right.body.decl.locals.length
  cut : Capabilities.forkCut c.current.ref_.body site left.body.decl right.body.decl = plainCut
  conditional : c.current.ref_.body.decl.body[c.current.pc]!.totalFork = false

def fork? (c : Cursor p W V) : Option (Fork c) :=
  match seen : Parallel.site c.current.ref_.body c.current.pc with
  | .error _ => none
  | .ok site =>
    if got : (p.findProc? site.left.name).isSome ∧ (p.findProc? site.right.name).isSome then
      let l : ProcRef p := ⟨site.left.name,got.1⟩
      let r : ProcRef p := ⟨site.right.name,got.2⟩
      if ok : VacantLocals l.body l.body.decl.locals.length ∧ VacantLocals r.body r.body.decl.locals.length ∧
          Capabilities.forkCut c.current.ref_.body site l.body.decl r.body.decl = plainCut ∧
          c.current.ref_.body.decl.body[c.current.pc]!.totalFork = false then
        some ⟨site,seen,l,r,rfl,rfl,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
      else none
    else none

namespace Fork
variable (f : Fork c) (ready : c.at e a)

def refused := c.goto f.site.unstarted c.current.slots
def first := Cursor.first f.left (c.current.slots.gather f.site.left.slots)
def second := Cursor.first f.right (c.current.slots.gather f.site.right.slots)
def parked (a : Activation) (l r : Thread) := Scheduler.Task.joining (suspend a f.site) f.site plainCut l r
def returns (l r : Bool) (x y : Template W V) :=
  c.goto (f.site.continuation l r) ((c.current.slots.restore f.site.left.slots x).restore f.site.right.slots y)

include f ready
theorem gate_ : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart f.site.leftPC f.site.unstarted) :=
  Cursor.instruction (ParallelReturn.site_calls _ _ _ f.located).2.1 ready

theorem optional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false := by
  obtain ⟨_,_,_,rfl⟩ := ready
  exact f.conditional

theorem decline (allow : (e.policy.admitParallel && permit a) = false) :
    ∃ b, Hosted.select d p cfg e.policy permit a (w,h) = .ok (.active b,w,h) ∧ f.refused.at e b := by
  have site := f.gate_ ready
  have optional := f.optional ready
  let b := {a with frame := {a.frame with pc := f.site.unstarted}}
  have no (pol : RunPolicy) (off : pol.admitParallel = false) : Scheduler.active p cfg pol a w = .ok (.active b,w) := by
    simp [Scheduler.active,hit site,optional,off,b,pure,Except.pure]
  refine ⟨b,?_,?_⟩
  · cases allowed : permit a
    · simp only [Hosted.select,site,optional,allowed,Bool.not_false,Bool.true_and,↓reduceIte]
      rw [no _ rfl]; rfl
    · have denied : e.policy.admitParallel = false := by simpa [allowed] using allow
      simp only [Hosted.select,allowed,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
      exact Hosted.Invocation.ordinary (no _ denied)
  · obtain ⟨bs,s,kept,rfl⟩ := ready
    exact ⟨bs,s,kept,rfl⟩

theorem launch (allow : e.policy.admitParallel && permit a) :
    ∃ l r v, Hosted.select d p cfg e.policy permit a (w,h) = .ok (f.parked a (.active l) (.active r),v,h) ∧
      f.first.at e l ∧ f.second.at e r ∧ v.memory = w.memory := by
  obtain ⟨enabled,permitted⟩ := Bool.and_eq_true_iff.mp allow
  obtain ⟨bs,s,kept,rfl⟩ := ready
  have lf := f.left.resolve
  have rf := f.right.resolve
  rw [f.lf] at lf
  rw [f.rf] at rf
  obtain ⟨l,r,world,next,mem⟩ := launchAt (a := c.actual e bs s) (tick := 0) (w := w) (cfg := cfg)
    (policy := e.policy) f.located lf rf f.cut rfl (by simp [launches,enabled])
  have picked := Hosted.Invocation.ordinary (d := d) (h := h) next
  let make := fun (q : ProcRef p) arm banks =>
    (⟨Machine.frame q.body (gather (e.slots c.current.slots) arm),[],noGrants,banks,[]⟩ : Activation)
  refine ⟨make f.left f.site.left l,make f.right f.site.right r,world,?_,?_,?_,mem⟩
  · simp only [Hosted.select,permitted,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    exact picked
  · have good := Cursor.begins (args := c.current.slots.gather f.site.left.slots) (banks := l) f.lv e
    rw [e.args] at good
    exact good
  · have good := Cursor.begins (args := c.current.slots.gather f.site.right.slots) (banks := r) f.rv e
    rw [e.args] at good
    exact good

theorem join (l : (Head.returned (p := p) first_ x).at e u) (r : (Head.returned (p := p) second_ y).at e v) :
    ∃ b, Hosted.step d p cfg e.policy i (w,h) (f.parked a u v) permit = .ok (.active b,w,h) ∧
      (f.returns first_ second_ x y).at e b := by
  obtain ⟨lb,rfl⟩ := l
  obtain ⟨rb,rfl⟩ := r
  let l := Scheduler.Task.returned (.returned first_ (e.slots x)) noGrants lb
  let r := Scheduler.Task.returned (.returned second_ (e.slots y)) noGrants rb
  have got : ∃ banks, Hosted.step d p cfg e.policy i (w,h) (f.parked a l r) permit =
      .ok (.active (joined a f.site first_ second_ (e.slots x) (e.slots y) banks),w,h) := by
    obtain ⟨bs,s,kept,rfl⟩ := ready
    simp only [parked,Hosted.step,Scheduler.visit,l,r,rejoin,bind,Except.bind,pure,Except.pure]
    exact ⟨_,rfl⟩
  obtain ⟨banks,step_⟩ := got
  obtain ⟨bs,s,kept,rfl⟩ := ready
  refine ⟨_,step_,banks,s,kept,?_⟩
  dsimp only [joined,suspend,returns,Cursor.goto,Cursor.actual,Point.frame]
  rw [ParallelReturn.joined_slots,e.restore_slots _ _ _ (fun _ _ => rfl),e.restore_slots _ _ _ (fun _ _ => rfl)]
end Fork

end Vive.Core.Reference.Interleaving.Segments
