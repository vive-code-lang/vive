-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Call
import Vive.Compiler.Correspondence.Tasks.Reply.Projection
import Vive.Compiler.Correspondence.Tasks.Partition.Launch

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Task Activation)
open Partition (position original Gate supplied)
open Interleaving (noGrants plainCut suspend)
open Reply (standing)

variable {a : Activation} {rest : Slots}

private theorem preflight (body : Partition.Certificate a.frame.proc target dir rest.size)
    (size : parent.length < UInt64.size) (fits : pivot ≤ parent.length)
    (h : Part p path log (.active (position a 0 (Partition.begin_ parent pivot.toUInt64 rest))) finish) :
    Part p path log (.active (position a 3 (Partition.splitAt parent pivot.toUInt64 rest))) finish := by
  have measured := h.forced (body.site 0) True.intro (fun _ _ _ => Partition.measure_step body)
  have compared := measured.forced (body.site 1) True.intro (fun _ _ _ =>
    Partition.compare_step body size (Nat.lt_of_le_of_lt fits size))
  rw [if_pos fits] at compared
  exact compared.forced (body.site 2) True.intro (fun _ _ _ => Partition.subtract_step body)

theorem Part.enter (g : Gate p q dir rest.size) (size : parent.length < UInt64.size) (fits : pivot ≤ parent.length)
    (h : Part p path log (.active (original q (supplied parent pivot.toUInt64 rest) stack banks saved)) finish) :
    let from_ := original q (supplied parent pivot.toUInt64 rest) stack banks saved
    ∃ bs, Part p path log (.active (standing g from_ parent pivot bs)) finish := by
  let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
  have start : position a 0 (Partition.begin_ parent pivot.toUInt64 rest) = a := by
    simp [position,a,original,Machine.frame,Partition.own_slots g.helper.vacant]
  change Part p path log (.active a) finish at h
  rw [←start] at h
  have part := preflight (a := a) g.helper size fits h
  exact Part.invoke (call := Partition.helperCall a parent pivot rest) part rfl (g.helper.site 3)
    (Partition.prepared size fits) g.dispatch g.cut

def denied (d : Activation) (site : Parallel.Site) := position d site.unstarted d.frame.slots

def declined (d : Activation) (site : Parallel.Site) (path : List Scheduling.Side) (log : List Stamp) :=
  ∃ w, (⟨path,.active d,.active (denied d site),w,w⟩ : Stamp) ∈ log

def fork (d : Activation) (site : Parallel.Site) (left right : Activation) :=
  Task.joining (suspend d site) site plainCut (.active left) (.active right)

def issued (d : Activation) (site : Parallel.Site) (left right : Activation)
    (path : List Scheduling.Side) (log : List Stamp) :=
  ∃ w v, (⟨path,.active d,fork d site left right,w,v⟩ : Stamp) ∈ log

def nextWorker (g : Gate p q dir rest.size) (parent : ByteView) (cut : Nat) (banks : Array System.Row) :=
  original g.next.proc (g.nextArgs parent cut rest) [] banks []

def childWorker (g : Gate p q dir rest.size) (parent : ByteView) (cut : Nat) (banks : Array System.Row) :=
  original g.child.proc (g.childArgs parent cut rest) [] banks []

def raised (q : CheckedProc) (d : Activation) (arm : Parallel.Arm) (banks : Array System.Row) :=
  original q (Interleaving.gather d.frame.slots arm) [] banks []

/-- Resolve the gate selected by this particular schedule. The
    denial or issued pair appears at the same address in the log. -/
theorem Part.select {d : Activation} (found : Parallel.site d.frame.proc d.frame.pc = .ok site)
    (left : Machine.findProc p site.left.name = .ok first) (right : Machine.findProc p site.right.name = .ok second)
    (cut : Capabilities.forkCut d.frame.proc site first.decl second.decl = plainCut)
    (fallible : d.frame.proc.decl.body[d.frame.pc]!.totalFork = false) (free : d.held = noGrants)
    (h : Part p path log (.active d) finish) :
    (declined d site path log ∧ Part p path log (.active (denied d site)) finish) ∨
    ∃ lb rb, let l := raised first d site.left lb
             let r := raised second d site.right rb
             issued d site l r path log ∧ Part p path log (fork d site l r) finish := by
  have at_ := (ParallelReturn.site_calls _ _ _ found).2.1
  obtain ⟨cfg,policy,w,t,v,step,seen,rest_⟩ := h.ordinary at_ True.intro
  cases admit : policy.admitParallel with
  | false =>
    have hit : d.frame.proc.code[d.frame.pc]! = .step .joinStart site.leftPC site.unstarted :=
      Interleaving.hit at_
    have no : Scheduler.active p cfg policy d w = .ok (.active (denied d site),w) := by
      simp [Scheduler.active,hit,admit,fallible,denied,position]
      rfl
    cases step.symm.trans no
    exact .inl ⟨⟨w,seen⟩,rest_⟩
  | true =>
    obtain ⟨lb,rb,u,ran,_⟩ := Interleaving.launchAt (a := d) (w := w) (tick := 0)
      (policy := policy) (cfg := cfg) (fork := site) found left right
      cut free (by simp [Interleaving.launches,admit])
    change Scheduler.active p cfg policy d w = .ok (fork d site (raised first d site.left lb)
      (raised second d site.right rb),u) at ran
    cases step.symm.trans ran
    exact .inr ⟨lb,rb,⟨w,_,seen⟩,rest_⟩

theorem Part.dispatch (g : Gate p q dir rest.size)
    (h : Part p path log (.active (standing g a parent cut banks)) finish) :
    let d := standing g a parent cut banks
    (declined d g.site path log ∧ Part p path log (.active (denied d g.site)) finish) ∨
    ∃ lb rb, let l := nextWorker g parent cut lb
             let r := childWorker g parent cut rb
             issued d g.site l r path log ∧ Part p path log (fork d g.site l r) finish := by
  exact Part.select (d := standing g a parent cut banks) g.found g.next.found g.child.found g.split g.fallible rfl h

end Vive.Compiler.Correspondence.Tasks.History
