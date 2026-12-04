-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.History
import Vive.C.Service.Body.Scheduling.Trajectories

/-!
# Marking the actual C schedule

The interpreter records the selected statement before each live
turn. Retrying a blocked acquire records another attempt on that
lane. A stopped task produces an empty suffix for all budgets.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

open Vive.Runtime.Service (RunOptions)

inductive Trace (defs : Definitions) (cfg : RunOptions) (how : Starts) (ticks : Nat → Nat) :
    Nat → Nat → State → List Mark → State → Prop where
  | empty : Trace defs cfg how ticks i 0 s [] s
  | done (stop_ : s.1.stopped) : Trace defs cfg how ticks i (k+1) s [] s
  | step (live : s.1.stopped = false) (first : (Scheduling.step defs (how.select (ticks i)).1 (how.select (ticks i)).2 s).run cfg = some t)
      (more : Trace defs cfg how ticks (i+1) k t es z) :
      Trace defs cfg how ticks i (k+1) s (mark s (how.select (ticks i)).1::es) z

private theorem take_ {how : Starts} (live : s.1.stopped = false) (first : (step defs (how.select (ticks i)).1 (how.select (ticks i)).2 s).run cfg = some t) :
    walk defs cfg how ticks i (k+1) s = walk defs cfg how ticks (i+1) k t := by
  simp only [walk,Driver.walk,driver,live,Bool.false_eq_true,if_false,first]

variable {defs : Definitions} {cfg : RunOptions} {ticks : Nat → Nat} {how : Starts}

theorem Trace.visited (trace : Trace defs cfg how ticks i k s es t) : walk defs cfg how ticks i k s = some t := by
  induction trace with
  | empty => rfl
  | done h => exact walk_stopped h
  | step live first _ ih => rw [take_ live first,ih]

theorem points (ok : Resolves defs cfg how goal n s) (i k : Nat) :
    ∃ es t, Trace defs cfg how ticks i k s es t := by
  induction k generalizing i s with
  | zero => exact ⟨_,_,.empty⟩
  | succ k ih =>
    cases live : s.1.stopped
    · obtain ⟨t,first,next⟩ := ok.tick (ticks i)
      obtain ⟨es,z,tail⟩ := ih next (i+1)
      exact ⟨_,_,.step live first tail⟩
    · exact ⟨_,_,.done live⟩

def Protects (defs : Definitions) (goal : Goal) (how : Starts := true) :=
  ∀ s, goal.always s → ∀ i, Checked defs s (how.select i).2

inductive Story : Runtime.Publication → List Mark → Runtime.Publication → Prop where
  | nil : Story s [] s
  | step (more : Story e.next es t) : Story e.before (e::es) t

structure Receipt (s : State) (es : List Mark) (t : State) (earlier : List Mark := []) : Prop where
  legal : Legal t
  record : Ledger t (es.reverse ++ earlier)
  story : Story (snapshot s.2) es (snapshot t.2)

theorem Receipt.ledger (report : Receipt s es t) : Ledger t es.reverse := by simpa using report.record

theorem Receipt.waiters (report : Receipt s es t) : waiting t.1 ≤ 1 := report.legal.1.2

theorem Trace.receipt (trace : Trace defs cfg how ticks i k s es z) (ok : Resolves defs cfg how goal n s)
    (intact : Protects defs goal how) (log : Ledger s before) : Receipt s es z before := by
  induction trace generalizing before with
  | empty | done => exact ⟨(intact _ ok.invariant 0).1,log,.nil⟩
  | step live first _ ih =>
    have follows := (intact _ ok.invariant _).2 _ _ _ first
    obtain ⟨u,seen,next⟩ := ok.tick _
    cases Option.some.inj (seen.symm.trans first)
    obtain ⟨legal,record,story⟩ := ih next (log.next follows)
    rw [follows.1] at story
    exact ⟨legal,by simpa using record,.step story⟩

theorem from_entry {a : Active} (ran : defs.start input = some a)
    (ok : Resolves defs cfg how goal n (bootAt .effect a)) (intact : Protects defs goal how)
    (ticks : Nat → Nat) (k : Nat) :
    ∃ es t, Trace defs cfg how ticks 0 k (bootAt .effect a) es t ∧ Receipt (bootAt .effect a) es t := by
  obtain ⟨es,t,trace⟩ := points (ticks := ticks) ok 0 k
  exact ⟨_,_,trace,trace.receipt ok intact (.initial (start ran) (intact _ ok.invariant 0).1)⟩

end Vive.C.Service.Body.Scheduling.Publishing
