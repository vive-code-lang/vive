-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Dispatch
import ViveProofs.Concurrency.Interference.Reachable

/-! The left-priority scheduler executes a complete left invocation,
    then a complete right invocation, then collects both exits. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference
open Confluence (Job Thread)
open Interference (Move Chain Action)
open Vive.Runtime.Service (RunOptions)

abbrev StateWith (σ : Type) := Job × σ

def current (f : Machine.Frame) (stack : List Machine.Continuation) (m : σ) : StateWith σ := (.live ⟨f,stack⟩,m)
def final (result_ : Machine.Stop) (m : σ) : StateWith σ := (.done result_,m)
def stop (tag : Bool) (slots : Slots) (m : σ) : StateWith σ := (.done (.returned tag slots),m)

def pulse (act : Action σ) (x y : StateWith σ) := Move act 0 x.1 x.2 y.1 y.2
abbrev Steps (act : Action σ) := Chain (pulse act)
abbrev ordered (p : Checked) (cfg : RunOptions) (policy : RunPolicy) := Steps (Interference.advance p cfg policy)

private def before (a : Thread) (site : Parallel.Site) (r : Thread) (x : StateWith σ) : StateWith σ :=
  (.join a site x.1 (.live r),x.2)

private def after (a : Thread) (site : Parallel.Site) (ok : Bool) (slots : Slots) (x : StateWith σ) : StateWith σ :=
  (.join a site (.done (.returned ok slots)) x.1,x.2)

private theorem prefer (step : pulse act x y) : pulse act (before a site r x) (before a site r y) := by
  refine .left ?_ step
  rw [Interference.turn,step.live]
  rfl

private theorem later (step : pulse act x y) : pulse act (after a site l ls x) (after a site l ls y) := by
  refine .right ?_ step
  rw [Interference.turn,step.live]
  rfl

theorem in_left (r : Steps act (left,m) i (u,v)) :
    Steps act (.join a site left (.live right),m) i (.join a site u (.live right),v) :=
  r.map (before a site right) (fun h => prefer h)

theorem in_right (lrun : Steps act (left,m) i (stop l ls m₁)) (rrun : Steps act (.live right,m₁) j (u,v)) :
    Steps act (.join a site left (.live right),m) (i+j) (.join a site (.done (.returned l ls)) u,v) :=
  (in_left lrun).append (rrun.map (after a site l ls) (fun h => later h))

theorem collected (lrun : Steps act (.live left,m) i (stop l ls m₁)) (rrun : Steps act (.live right,m₁) j (stop r rs m₂))
    (more : Steps act (Confluence.resume a site l r ls rs,m₂) k target) :
    Steps act (.join a site (.live left) (.live right),m) (i+j+(k+1)) target := by
  have release : pulse act (after a site l ls (stop r rs m₂)) (Confluence.resume a site l r ls rs,m₂) := .collect
  exact (in_right lrun rrun).append (.next release more)

def enabled (policy : RunPolicy) (f : Machine.Frame) := policy.admitParallel || f.proc.decl.body[f.pc]!.totalFork

theorem negate {a b : Bool} : (!a && !b) = !(a || b) := by cases a <;> cases b <;> rfl

theorem launch {f : Machine.Frame} (site : Parallel.site f.proc f.pc = .ok gate) (start : enabled policy f)
    (left : Machine.findProc p gate.left.name = .ok lp) (right : Machine.findProc p gate.right.name = .ok rp) :
    pulse (Interference.advance p cfg policy) (current f stack m)
      (.join ⟨parked f gate,stack⟩ gate (.live ⟨Machine.frame lp (Interleaving.gather f.slots gate.left),[]⟩)
        (.live ⟨Machine.frame rp (Interleaving.gather f.slots gate.right),[]⟩),m) := by
  have atPC := (ParallelReturn.site_calls _ _ _ site).2.1
  unfold enabled at start
  apply Move.act
  simp [current,Interference.advance,atPC,Confluence.fork,negate,start,site,Confluence.child,parked,left,right,
    bind,Except.bind,pure,Except.pure,Except.map]

theorem deny {f : Machine.Frame} (site : Parallel.site f.proc f.pc = .ok gate) (no : enabled policy f = false) :
    pulse (Interference.advance p cfg policy) (current f stack m) (current {f with pc := gate.unstarted} stack m) := by
  have atPC := (ParallelReturn.site_calls _ _ _ site).2.1
  unfold enabled at no
  apply Move.act
  simp [current,Interference.advance,atPC,Confluence.fork,negate,no,pure,Except.pure,Except.map]

export ViveProofs.Concurrency.Interference (direct)

theorem regular {f : Machine.Frame} (pc : f.proc.code[f.pc]? = some i) (plain : direct i)
    (go : Machine.advance p policy f stack m = .ok out) :
    pulse (Interference.advance p cfg policy) (current f stack m) (Confluence.body out,Confluence.memory out) := by
  apply Move.act
  rw [Interference.agrees (a := ⟨f,stack⟩) pc plain]
  simp only [current,go,Except.map]

end ViveProofs.Concurrency.Serial
