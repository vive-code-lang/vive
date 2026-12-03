-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix
import Vive.Core.Reference.Provider.Caller

/-!
# Interruption of a serial invocation

A fault is an explicit terminal machine transition. A blocked
configuration admits no provider step. `Interrupts` records a
finite execution ending in either event and the exact number of
successful transitions to the interrupting instruction. The
unbounded predicates agree with `Execution` and `Prefix`.
-/
namespace Vive.Core.Reference.Provider

open Machine
open ParallelReturn (resumeCaller withCaller unwind)

variable {p : Checked} {policy : RunPolicy} {oracle : Oracle σ}

inductive Incident where
  | fault (message : String)
  | blocked
  deriving DecidableEq, Repr

def Incident.settle (cause : Incident) (ks : List Continuation) (m : Memory) :=
  match cause with
  | .fault _ => unwind ks m
  | .blocked => m

@[simp] theorem Incident.settle_nil (cause : Incident) (m : Memory) : cause.settle [] m = m := by
  cases cause <;> rfl

@[simp] theorem Incident.settle_append (cause : Incident) (m : Memory) :
    cause.settle (ks ++ rest) m = cause.settle rest (cause.settle ks m) := by
  cases cause <;> simp [settle,unwind,Destruction.unwindValues]

def Blocked (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (f : Frame)
    (ks : List Continuation) (m : Memory) (h : σ) :=
  ∀ {n k}, ¬ Step p policy oracle f ks m h n k

inductive Interrupts (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) :
    Nat → Frame → List Continuation → Memory → σ → Incident → Memory → σ → Prop where
  | fault (stop : Step p policy oracle f ks m h (.stop (.fault why) n) k) :
      Interrupts p policy oracle 0 f ks m h (.fault why) n k
  | blocked (at_ : Blocked p policy oracle f ks m h) :
      Interrupts p policy oracle 0 f ks m h .blocked m h
  | next (go : Step p policy oracle f ks m h (.next g ls b) c)
      (tail : Interrupts p policy oracle fuel g ls b c cause n k) :
      Interrupts p policy oracle (fuel+1) f ks m h cause n k

def Interrupted (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (f : Frame)
    (ks : List Continuation) (m : Memory) (h : σ) (cause : Incident) (n : Memory) (k : σ) :=
  ∃ fuel, Interrupts p policy oracle fuel f ks m h cause n k

theorem Interrupted.next (first : Step p policy oracle f ks m h (.next g ls a) b)
    (rest : Interrupted p policy oracle g ls a b cause n k) :
    Interrupted p policy oracle f ks m h cause n k := by
  obtain ⟨_,go⟩ := rest
  exact ⟨_,.next first go⟩

theorem Interrupts.execution (run : Interrupts p policy oracle fuel f ks m h cause n k) (eq : cause = .fault msg) :
    Execution p policy oracle f ks m h (.fault msg) n k := by
  induction run with
  | fault stop => cases eq; exact .stop stop
  | blocked => cases eq
  | next first _ ih => exact .next first (ih eq)

theorem Execution.interrupted (run : Execution p policy oracle f ks m h outcome n k) (eq : outcome = .fault msg) :
    Interrupted p policy oracle f ks m h (.fault msg) n k := by
  induction run with
  | stop last => cases eq; exact ⟨0,.fault last⟩
  | next first _ ih => exact .next first (ih eq)

theorem Interrupted.fault_iff :
    Interrupted p policy oracle f ks m h (.fault msg) n k ↔ Execution p policy oracle f ks m h (.fault msg) n k :=
  ⟨fun ⟨_,at_⟩ => at_.execution rfl,fun run => run.interrupted rfl⟩

theorem Prefix.interrupted (pre : Prefix p policy oracle root args m₀ h₀ f ks m h)
    (issue : Interrupted p policy oracle f ks m h cause n k) :
    Interrupted p policy oracle (frame root args) [] m₀ h₀ cause n k := by
  induction pre with
  | begin => exact issue
  | next _ step ih => exact ih (.next step issue)

theorem Interrupts.reached (run : Interrupts p policy oracle fuel f ks m h cause n k) (eq : cause = .blocked)
    (pre : Prefix p policy oracle root args m₀ h₀ f ks m h) :
    ∃ g ls, Prefix p policy oracle root args m₀ h₀ g ls n k ∧ Blocked p policy oracle g ls n k := by
  induction run with
  | fault => cases eq
  | blocked at_ => exact ⟨_,_,pre,at_⟩
  | next first _ ih => exact ih eq (.next pre first)

def Stalls (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (q : CheckedProc) (args : Slots) (m : Memory) (h : σ)
    (n : Memory) (k : σ) :=
  ∃ g ls, Prefix p policy oracle q args m h g ls n k ∧ Blocked p policy oracle g ls n k

theorem Interrupted.blocked_iff : Interrupted p policy oracle (frame root args) [] m h .blocked n k ↔
    Stalls p policy oracle root args m h n k :=
  ⟨fun ⟨_,at_⟩ => at_.reached rfl .begin,fun ⟨_,_,pre,block⟩ => pre.interrupted ⟨0,.blocked block⟩⟩

end Vive.Core.Reference.Provider
