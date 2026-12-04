-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.History
import Vive.C.Service.Body.Scheduling.Recording

/-!
# Marking the actual C schedule

The interpreter records the selected statement before each live
turn. Retrying a blocked acquire records another attempt on that
lane. A stopped task produces an empty suffix for all budgets.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

open Vive.Runtime.Service (RunOptions)

abbrev Trace := Recording.Trace mark

variable {defs : Definitions} {cfg : RunOptions} {ticks : Nat → Nat} {how : Starts}

theorem Trace.visited (trace : Trace defs cfg how ticks i k s es t) : walk defs cfg how ticks i k s = some t :=
  Recording.Trace.visited trace

theorem points (ok : Resolves defs cfg how goal n s) (i k : Nat) :
    ∃ es t, Trace defs cfg how ticks i k s es t := Recording.points mark ok i k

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
