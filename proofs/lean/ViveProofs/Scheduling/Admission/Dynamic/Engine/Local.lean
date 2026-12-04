-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (findProc Frame)
open Provider.Replay (Request request?)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}

/-- The two immediate children of a parallel launch must
    have local bodies. They may themselves invoke providers. -/
def Internal (p : Checked) (name : String) := ∀ {q}, findProc p name = .ok q → q.decl.nativeLeaf.isNone

def Body (e : Engine σ) (p : Checked) (name : String) := e.service.isSome → Internal p name

theorem fixed_body : fixed.Body p name := by simp [Body,fixed]

def Children (p : Checked) := ∀ {q pc site}, q ∈ p.procs → Parallel.site q pc = .ok site →
  Internal p site.left.name ∧ Internal p site.right.name

def Resolved (p : Checked) (name : String) := ∃ q, Machine.findProc p name = .ok q ∧ q.decl.nativeLeaf.isNone

def WorkersReady (p : Checked) := ∀ {q pc site}, q ∈ p.procs → Parallel.site q pc = .ok site →
  Resolved p site.left.name ∧ Resolved p site.right.name

theorem Resolved.internal (h : Resolved p name) : Internal p name := by
  obtain ⟨_,found,plain⟩ := h
  intro q sel
  cases Except.ok.inj (found.symm.trans sel)
  exact plain

theorem WorkersReady.children (h : WorkersReady p) : Children p := fun member site =>
  ⟨Resolved.internal (h member site).1,Resolved.internal (h member site).2⟩

def Schedulable (e : Engine σ) (p : Checked) := e.service.isSome → Children p

theorem fixed_local : fixed.Schedulable p := by simp [Schedulable,fixed]

theorem present {q : Request p f} (r : e.ask p f = some (q,poll)) : e.service = some poll := by
  cases svc : e.service <;> simp [ask,svc] at r
  cases req : request? p f <;> simp [req] at r
  simp [r.2]

theorem asked (call : f.proc.code[f.pc]? = some (.step (.call name ts args ws) yes no)) (b : e.Body p name) :
    e.ask p f = none := by
  cases r : e.ask p f
  · rfl
  rename_i pair
  obtain ⟨q,poll⟩ := pair
  have sel : e.service.isSome := by rw [present r]; rfl
  cases q with
  | mk _ _ _ _ _ _ _ _ _ _ site _ found leaf =>
    cases Option.some.inj (call.symm.trans site)
    have local_ := b sel found
    rw [leaf] at local_
    cases local_

theorem ordinary (site : f.proc.code[f.pc]? = some (.step .joinStart yes no)) : e.ask p f = none := by
  cases r : e.ask p f
  · rfl
  rename_i pair
  cases Option.some.inj (site.symm.trans pair.1.site)

theorem absent (site : f.proc.code[f.pc]? = none) : e.ask p f = none := by
  cases e.ask p f
  · rfl
  rename_i pair
  cases site.symm.trans pair.1.site

theorem missing (site : f.proc.code[f.pc]? = none) (act : e.step p pol f ks m x next y) : False := by
  simp [step,absent site,Machine.advance,site,throw] at act

end ViveProofs.Scheduling.Admission.Dynamic.Engine
