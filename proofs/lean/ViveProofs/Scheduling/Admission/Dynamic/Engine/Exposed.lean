-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine.Outside

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Stop)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}
open Interleaving (gather)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open Confluence (Job Thread)
open Interference (Move)
open Serial (pulse Steps current final stop parked resumed enabled)
variable {cfg : RunOptions} {x : Memory × σ}
open Serial (between)
open Provider.Replay (Request)

/-- An instruction separate from the three carrier calls
    implementing a fork. Their effects are executed by the
    child activations and the scheduler's collection step. -/
def Exposed (p : Checked) (f : Frame) := ∀ {q pc site}, q ∈ p.procs → Parallel.site q pc = .ok site → f.proc = q →
  f.pc ≠ site.leftPC ∧ f.pc ≠ site.rightYes ∧ f.pc ≠ site.rightNo

theorem Exposed.left (h : Exposed p target) (mem : f.proc ∈ p.procs) (gate : Parallel.site f.proc f.pc = .ok fork) :
    target ≠ {f with pc := fork.leftPC} := by
  rintro rfl
  exact (h mem gate rfl).1 rfl

theorem Exposed.right (h : Exposed p target) (mem : f.proc ∈ p.procs) (gate : Parallel.site f.proc f.pc = .ok fork) :
    target ≠ between f fork l ls := by
  rintro rfl
  obtain ⟨_,pos,neg⟩ := h mem gate rfl
  cases l
  · exact neg rfl
  · exact pos rfl

def LocalCall (p : Checked) (f : Frame) :=
  ∃ name ts args ws y n, f.proc.code[f.pc]? = some (.step (.call name ts args ws) y n) ∧ Resolved p name

theorem exposed (ready : WorkersReady p) (off : ¬LocalCall p f) : Exposed p f := by
  intro q pc fork mem gate same
  obtain ⟨L,R⟩ := ready mem gate
  obtain ⟨_,_,⟨_,l⟩,⟨_,r,s⟩⟩ := ParallelReturn.site_calls _ _ _ gate
  unfold LocalCall at off
  rw [same] at off
  exact ⟨fun e => off ⟨_,_,_,_,_,_,e.symm ▸ l,L⟩,fun e => off ⟨_,_,_,_,_,_,e.symm ▸ r,R⟩,
    fun e => off ⟨_,_,_,_,_,_,e.symm ▸ s,R⟩⟩

theorem visible (ready : WorkersReady p) (q : Request p f) : Exposed p f := by
  apply exposed ready
  rintro ⟨_,_,_,_,_,_,line,proc,found,local_⟩
  cases q with
  | mk _ _ _ _ _ _ _ _ _ _ site _ resolved native =>
    cases Option.some.inj (site.symm.trans line)
    cases Except.ok.inj (found.symm.trans resolved)
    rw [native] at local_
    cases local_

end ViveProofs.Scheduling.Admission.Dynamic.Engine
