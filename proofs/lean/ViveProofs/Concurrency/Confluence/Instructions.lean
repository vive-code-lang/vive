-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Machine

/-! Instructions admitted by the confluence proof and the fork they
    project from an actual scheduler activation. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference
open Scheduler (Activation)

def instruction : Instr → Bool
  | .step .choice .. | .step .joinStart .. => true
  | i => basic i

def Thread.eligible (a : Thread) := a.frame.proc.code[a.frame.pc]?.any instruction

def child (p : Checked) (s : Slots) (arm : Parallel.Arm) : Result Machine.Frame := do
  let q ← Machine.findProc p arm.name
  return Machine.frame q (Interleaving.gather s arm)

def fork (p : Checked) (policy : RunPolicy) (a : Thread) (no : Nat) : Result Job := do
  let f := a.frame
  if !policy.admitParallel && !f.proc.decl.body[f.pc]!.totalFork then
    return .live {a with frame := {f with pc := no}}
  let site ← Parallel.site f.proc f.pc
  let l ← child p f.slots site.left
  let r ← child p f.slots site.right
  let parked := moveArgs f.slots (site.left.slots ++ site.right.slots)
  return .join {a with frame := {f with slots := parked}} site (.live ⟨l,[]⟩) (.live ⟨r,[]⟩)

theorem started {a : Activation} (atPC : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (ran : Scheduler.active p cfg policy a w = .ok (t,v)) :
    fork p policy (thread a) n = .ok (job t) ∧ v.memory = w.memory := by
  simp only [Scheduler.active,Interleaving.hit atPC] at ran
  simp only [fork,thread]
  split at ran
  · rename_i denied
    rw [if_pos denied]
    cases ran
    exact ⟨rfl,rfl⟩
  · rename_i permit
    rw [if_neg permit]
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨site,gate,rest⟩ := Result.bind_ok ran
    obtain ⟨l,left,rest⟩ := Result.bind_ok rest
    obtain ⟨r,right,rest⟩ := Result.bind_ok rest
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok rest
    cases done
    change child p a.frame.slots site.left = .ok l at left
    change child p a.frame.slots site.right = .ok r at right
    simp only [gate,left,right,bind,Except.bind]
    exact ⟨rfl,rfl⟩

theorem alternatives (ok : instruction i) :
    basic i ∨ (∃ y n, i = .step .choice y n) ∨ (∃ y n, i = .step .joinStart y n) := by
  cases i <;> try exact .inl ok
  case step op y n =>
    cases op <;> try exact .inl ok
    case choice => exact .inr (.inl ⟨y,n,rfl⟩)
    case joinStart => exact .inr (.inr ⟨y,n,rfl⟩)

end ViveProofs.Concurrency.Confluence
