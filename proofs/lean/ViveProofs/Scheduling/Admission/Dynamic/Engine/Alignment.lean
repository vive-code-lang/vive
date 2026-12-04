-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Gate
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Stack
import ViveProofs.Concurrency.Serial.Return

/-! At a checked instruction the left-priority scheduler and serial machine
    either agree on the next observation or start a pair of local calls.
    A declined fork belongs to the first case. -/
namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference Machine
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Serial (Known pulse current parked)
open Interleaving (gather)

variable {e : Engine σ} {p : Checked} {cfg : RunOptions} {pol : RunPolicy}
    {f : Frame} {stack : List Continuation} {x : Memory × σ}

def Aligned (e : Engine σ) (p : Checked) (cfg : RunOptions) (pol : RunPolicy)
    (f : Frame) (stack : List Continuation) (x : Memory × σ) : Prop :=
  ∀ {v}, pulse (e.action p cfg pol) (current f stack x) v ↔
    ∃ out r, e.step p pol f stack x.1 x.2 out r ∧ v = viewed (out,r)

theorem Aligned.scheduled (h : e.Aligned p cfg pol f stack x) (one : e.step p pol f stack x.1 x.2 out r) :
    pulse (e.action p cfg pol) (current f stack x) (viewed (out,r)) :=
  h.mpr ⟨out,r,one,rfl⟩

theorem same_next (s : pulse op state_ y) (r : pulse op state_ z) : y = z :=
  Prod.ext (s.unique r).1 (s.unique r).2

private theorem aligned_of_step (serial : e.step p pol f stack x.1 x.2 out r)
    (scheduled : pulse (e.action p cfg pol) (current f stack x) (viewed (out,r))) :
    e.Aligned p cfg pol f stack x := by
  intro v
  constructor
  · exact fun h => ⟨out,r,serial,same_next h scheduled⟩
  · rintro ⟨_,_,other,rfl⟩
    obtain ⟨rfl,rfl⟩ := serial.unique other
    exact scheduled

structure Launch (e : Engine σ) (p : Checked) (pol : RunPolicy)
    (f : Frame) (stack : List Continuation) (x : Memory × σ) (site : Parallel.Site) : Prop where
  found : Parallel.site f.proc f.pc = .ok site
  accepts : e.accepts pol x f
  serial : e.step p pol f stack x.1 x.2 (.next {f with pc := site.leftPC} stack x.1) (e.consume f x).2

theorem classify (e : Engine σ) (cfg : RunOptions) (pol : RunPolicy) (x : Memory × σ)
    (ok : Serial.replayable p) (known : Known p f stack) :
    e.Aligned p cfg pol f stack x ∨ ∃ site, e.Launch p pol f stack x site := by
  cases pc : f.proc.code[f.pc]?
  · left
    intro v
    constructor
    · exact fun h => (missing_move pc h).elim
    · rintro ⟨_,_,h,_⟩
      exact (missing pc h).elim
  rcases Serial.ordinary (Serial.replayable.site ok known.1 pc) pc with simple | ⟨_,_,rfl⟩
  · exact .inl (fun {_} => plain pc simple)
  obtain ⟨fork,site,guard⟩ := Serial.replayable.fork ok known.1 pc
  cases pc.symm.trans (ParallelReturn.site_calls _ _ _ site).2.1
  have send := dispatch (e := e) (p := p) (pol := pol) (ks := stack) (x := x) site guard
  cases on : e.accepts pol x f
  · simp only [on,Bool.false_eq_true,if_false] at send
    exact .inl (aligned_of_step send (declined site on))
  simp only [on,if_true] at send
  exact .inr ⟨fork,site,on,send⟩

theorem Launch.workers (h : e.Launch p pol f stack x site) (step : pulse (e.action p cfg pol) (current f stack x) target) :
    ∃ lp rp, findProc p site.left.name = .ok lp ∧ findProc p site.right.name = .ok rp ∧
      target = (.join ⟨parked f site,stack⟩ site (.live ⟨frame lp (gather f.slots site.left),[]⟩)
        (.live ⟨frame rp (gather f.slots site.right),[]⟩),e.consume f x) := by
  have pc := (ParallelReturn.site_calls _ _ _ h.found).2.1
  obtain ⟨move,_⟩ := lower (a := ⟨f,stack⟩) (ordinary pc) step
  obtain ⟨lp,rp,lf,rf⟩ := Serial.arms_found h.found h.accepts move
  exact ⟨lp,rp,lf,rf,same_next step (start h.found h.accepts lf rf)⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
