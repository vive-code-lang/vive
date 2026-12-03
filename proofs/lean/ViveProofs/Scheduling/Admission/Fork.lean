-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Sites
import ViveProofs.Scheduling.Admission.Machine
import Vive.Core.Reference.Interleaving.Running

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation)
open Vive.Compiler.Correspondence.Lexical (denyOp)

def gate (a : Activation) := a.frame.proc.code[a.frame.pc]? matches some (.step .joinStart ..)
def mandatory (a : Activation) := a.frame.proc.decl.body[a.frame.pc]!.totalFork
def launch (policy : RunPolicy) (a : Activation) (choice : Bool) := mandatory a || (policy.admitParallel && choice)

def adjust (policy : RunPolicy) (a : Activation) (choice : Bool) :=
  if gate a && !mandatory a && !choice then {policy with admitParallel := false} else policy

theorem instruction {a : Activation} (yes : gate a) : ∃ y n, a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n) := by
  unfold gate at yes
  split at yes
  · exact ⟨_,_,by assumption⟩
  · contradiction

theorem decision (policy : RunPolicy) {a : Activation} (choice : Bool) (here : gate a) :
    (!(adjust policy a choice).admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) =
      !launch policy a choice := by
  cases flag : a.frame.proc.decl.body[a.frame.pc]!.totalFork <;> cases perm : policy.admitParallel <;> cases choice <;>
    simp [adjust,here,launch,flag,perm,mandatory]

namespace Mask
variable {a : Activation}

def matchesVote (ds : Mask) (policy : RunPolicy) (a : Activation) (choice : Bool) :=
  gate a → launch policy a choice = (!ds.rejects a.frame.proc a.frame.pc && launch policy a true)

def admit (ds : Mask) (a : Activation) := !ds.rejects a.frame.proc a.frame.pc

theorem optional {ds : Mask} (reject : ds.rejects a.frame.proc a.frame.pc) (some_ : gate a) : mandatory a = false := by
  obtain ⟨_,_,hit⟩ := instruction some_
  have seen := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1
  have live := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp reject).1).2 _ seen
  simpa [mandatory] using live

theorem assigned (ds : Mask) (policy : RunPolicy) (a : Activation) : ds.matchesVote policy a (ds.admit a) := by
  intro here
  cases mask : ds.rejects a.frame.proc a.frame.pc
  · simp [mask,admit]
  · simp [mask,admit,launch,optional mask here]

private theorem enabled (ds : Mask) (kept : ds.rejects a.frame.proc a.frame.pc = false)
    (hit : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (same : (!policy.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) =
      (!other.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork)) :
    Scheduler.active (ds.graph p) cfg policy (ds.leaf a) w = (Scheduler.active p cfg other a w).map ds.pair := by
  have here := Interleaving.hit hit
  have after_ : (ds.proc a.frame.proc).code[a.frame.pc]? = some (.step .joinStart y n) := by rw [code,kept]; exact hit
  have now := Interleaving.hit after_
  simp only [Scheduler.active,leaf,frame,now,here,declaration,ds.site_eq _ _ kept,same]
  split
  · simp [pair,task,leaf,frame,kept,Except.map,pure,Except.pure]
  · simp only [bind,Except.bind,pure,Except.pure,resolve,Machine.frame]
    cases Parallel.site a.frame.proc a.frame.pc with
    | error => rfl
    | ok site =>
      cases l : Machine.findProc p site.left.name <;> simp only [l,Except.map] <;> try rfl
      cases r : Machine.findProc p site.right.name <;> simp only [r] <;> try rfl
      simp only [Capabilities.forkCut,declaration,entrySlots_eq]
      split
      · rfl
      · simp [pair,task,leaf,frame,kept,stack]

private theorem disabled (ds : Mask) (mask : ds.rejects a.frame.proc a.frame.pc)
    (hit : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (off : (!other.admitParallel && !a.frame.proc.decl.body[a.frame.pc]!.totalFork) = true) :
    Scheduler.active (ds.graph p) cfg policy (ds.leaf a) w = (Scheduler.active p cfg other a w).map ds.pair := by
  have before := Interleaving.hit hit
  have after_ : (ds.proc a.frame.proc).code[a.frame.pc]? = some (.step denyOp y n) := by
    simp [code,mask,hit,suppress]
  have now := Interleaving.hit after_
  simp [Scheduler.active,frame,leaf,before,now,after_,denyOp,off,Scheduler.advanceFrame,Machine.advance,
    runOp,readArg,IR.Cmp.eval,bind,Except.bind,pure,Except.pure,Except.map,pair,task]

theorem fork (ds : Mask) (hit : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (fits : ds.matchesVote policy a choice) :
    Scheduler.active (ds.graph p) cfg policy (ds.leaf a) w =
      (Scheduler.active p cfg (adjust policy a choice) a w).map ds.pair := by
  have at_ : gate a := by simp [gate,hit]
  have same := fits at_
  cases mask : ds.rejects a.frame.proc a.frame.pc
  · apply enabled ds mask hit
    rw [decision policy choice at_,same,mask]
    simp [launch,mandatory,Bool.and_comm]
  · apply disabled ds mask hit
    rw [decision policy choice at_,same,mask]
    simp

end Mask

end ViveProofs.Scheduling.Admission
