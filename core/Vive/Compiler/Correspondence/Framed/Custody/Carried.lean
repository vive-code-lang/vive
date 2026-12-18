-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Location
import Vive.Compiler.Correspondence.Continuations

/-! A concrete acquisition and its uninterrupted continuation until
    use. Throughout the suffix the issued reference remains live and
    its selected component can only move between enclosing products. -/
namespace Vive.Compiler.Correspondence.Framed.Custody
open Core Reference
open Frame.Order (Actual Performs Continuation Event)

structure Sample where
  pc : Nat
  slots : Slots
  events : List Event

namespace Loan

inductive Carries (l : Loan) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (start : Slots) (sample : Sample) :
    Nat → Slots → List Event → Nat → Prop
  | issued (past : Actual g q policy start sample.pc sample.slots sample.events)
      (hit : q.code[sample.pc]? = some (.step op y n))
      (act : Performs g q.decl policy sample.slots op event ok t) (issue : l.Issues sample.slots.size op) :
      Carries l g q policy start sample (if ok then y else n) t (sample.events ++ [event]) l.initial
  | jump (past : Carries l g q policy start sample pc s log i) (hit : q.code[pc]? = some (.jump y)) :
      Carries l g q policy start sample y s log i
  | step (past : Carries l g q policy start sample pc s log i)
      (hit : q.code[pc]? = some (.step op y n)) (act : Performs g q.decl policy s op event ok t)
      (same : Frame.Homes.stable op l.consumer = true) (motion : l.place.Motion s.size op i j) :
      Carries l g q policy start sample (if ok then y else n) t (log ++ [event]) j

variable {l : Loan} {q : CheckedProc} {start s t : Slots} {pc : Nat} {sample : Sample}

theorem Carries.level (trace : l.Carries g q policy start sample pc s log k) (init : l.initial ≤ l.place.route.length) :
    k ≤ l.place.route.length := by
  induction trace with
  | issued => exact init
  | jump _ _ ih => exact ih
  | step _ _ _ _ motion ih => exact motion.level ih

theorem Carries.holds (trace : l.Carries g q policy start sample pc s log k) : l.Holds sample.slots k s := by
  induction trace with
  | issued _ _ act issue => exact issue.receives act
  | jump _ _ ih => exact ih
  | step _ _ act same move ih => exact ih.next act same move

def Origins (op : Op) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (start : Slots)
    (sample : Sample) (pc : Nat) (s : Slots) (log : List Event) :=
  ∃ y n event ok t, Actual g q policy start sample.pc sample.slots sample.events ∧
    q.code[sample.pc]? = some (.step op y n) ∧ Performs g q.decl policy sample.slots op event ok t ∧
    Continuation g q policy (if ok then y else n) t (sample.events ++ [event]) pc s log

theorem Carries.issuedAt (trace : l.Carries g q policy start sample pc s log k) :
    Origins l.command g q policy start sample pc s log := by
  induction trace with
  | issued past hit act issue =>
    rw [issue.1] at act hit
    exact ⟨_,_,_,_,_,past,hit,act,.here⟩
  | jump _ hit ih =>
    obtain ⟨_,_,_,_,_,past,origin,issue,tail_⟩ := ih
    exact ⟨_,_,_,_,_,past,origin,issue,tail_.next (.jump hit)⟩
  | step _ hit act _ _ ih =>
    obtain ⟨_,_,_,_,_,past,origin,issue,tail_⟩ := ih
    exact ⟨_,_,_,_,_,past,origin,issue,tail_.next (.act hit act)⟩

def sampleAt (same expected : Op) (before prev : Sample) := if same = expected then before else prev

abbrev CarriesAt (l : Loan) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (start : Slots) (sample : Sample)
    (pc : Nat) (s : Slots) (log : List Event) (depth : Option Nat) :=
  ∀ k, depth = some k → l.Carries g q policy start sample pc s log k

theorem Action.follows (change : l.Action width op before after_) (size : s.size = width) (seen : l.CarriesAt g q policy start sample pc s log before)
    (run : Actual g q policy start pc s log) (hit : q.code[pc]? = some (.step op y n))
    (act : Performs g q.decl policy s op e ok t) :
    l.CarriesAt g q policy start (sampleAt op l.command ⟨pc,s,log⟩ sample)
      (if ok then y else n) t (log ++ [e]) after_ := by
  subst width
  intro k eq
  cases change with
  | issue h =>
    cases eq
    rw [sampleAt,if_pos (show op = l.command from h.1)]
    exact .issued run hit act h
  | retain safe motion =>
    cases eq
    have different : op ≠ l.command := by
      intro same
      simp [same,command,Frame.Homes.stable,ScalarInputs.primitiveKeeps,ScalarInputs.written] at safe
    rw [sampleAt,if_neg different]
    exact .step (seen _ rfl) hit act safe motion
  | end_ => contradiction

end Loan
end Vive.Compiler.Correspondence.Framed.Custody
