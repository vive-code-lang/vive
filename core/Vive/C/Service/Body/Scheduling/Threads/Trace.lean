-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Steps
import Vive.C.Service.Body.Scheduling.Threads.Balance
import Vive.C.Service.Body.Scheduling.Recording
import Vive.C.Service.Body.Scheduling.Starting.Execution

/-!
# Handle obligations throughout an actual C worker schedule

A path ledger follows the real scope at every turn, with the
creation bit from that turn. The ledger records all initial
invocations, joins and fatal creation failures. Only process
exit may drop an outstanding handle without joining it.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

open Vive.Runtime.Service (RunOptions)
abbrev Trace := Recording.Flow mark

inductive History (defs : Definitions) : State → List Event → State → Prop
  | done (ok : alive s) : History defs s [] s
  | next (live_ : s.1.stopped = false) (rule : Follows defs s e t) (tail : History defs t es z) : History defs s (e::es) z

theorem History.stays (log : History defs s es t) : alive t := by
  induction log with
  | done ok => exact ok
  | next _ _ _ ih => exact ih

theorem History.path (log : History defs s es t) (p : Path) : Ledger p (atPath s p) es (atPath t p) := by
  induction log with
  | done => exact .done
  | next _ step _ ih => exact .next (step.leases p) ih

theorem History.stopped (log : History defs s es t) (stop_ : s.1.stopped) : es = [] ∧ t = s := by
  cases log with
  | done => exact ⟨rfl,rfl⟩
  | next h _ _ => rw [h] at stop_; cases stop_

theorem History.crash (log : History defs s es t) (mem : e ∈ es) (hit : e.action.fatal) : t.1 = .exit 70 := by
  induction log with
  | done => contradiction
  | @next s e' z es t _ rule more ih =>
    rcases List.mem_cons.mp mem with eq | later
    · subst e'
      cases op : e.action <;> try {simp [op,Action.fatal] at hit}
      have issued := rule.response
      simp only [response,op] at issued
      have term : z = (.exit 70,s.2) := of_decide_eq_true issued
      rw [(more.stopped (by rw [term]; rfl)).2,term]
    · exact ih later

theorem History.normal (log : History defs s es t) (end_ : t.1 ≠ .exit 70) : Normal es := by
  intro e mem
  cases found : e.action.fatal
  · rfl
  · exact (end_ (log.crash mem found)).elim

theorem Trace.history (run : Trace defs cfg .either ticks i n s es t)
    (ok : Resolves defs cfg .either (monitor defs) bound s) : History defs s es t := by
  induction run with
  | empty | done => exact .done (intact ok.invariant)
  | step live_ first _ ih =>
    obtain ⟨u,seen,next⟩ := ok.tick _
    cases Option.some.inj (seen.symm.trans first)
    exact .next live_ (follows ok.invariant live_ first) (ih next)

def Recorded (defs : Definitions) (input : Inputs) (cfg : RunOptions) (pick : Starting.Decisions) (n : Nat) (es : List Event) (s : State) :=
  ∃ a, defs.start input = some a ∧ Trace defs cfg .either (packed ∘ pick) 0 n (bootAt .effect a) es s ∧
    History defs (bootAt .effect a) es s

theorem records (ok : Examined defs cfg main (monitor defs) bound .effect .either) (pick : Starting.Decisions) (n : Nat) :
    ∃ es s, Starting.run defs cfg main pick n = some s ∧ Recorded defs main.input cfg pick n es s := by
  obtain ⟨a,init,cert⟩ := ok
  obtain ⟨es,s,flow⟩ := Recording.flow mark (ticks := packed ∘ pick) cert 0 n
  exact ⟨es,s,by rw [←Starting.encoded,from_boot init,flow.visited],a,init,flow,Trace.history flow cert⟩

theorem Recorded.path (run : Recorded defs input cfg pick k es s) (p : Path) : Ledger p none es (atPath s p) := by
  obtain ⟨_,_,_,log⟩ := run
  simpa only [just_started] using log.path p

theorem Recorded.live (run : Recorded defs input cfg pick k es s) : alive s := by
  obtain ⟨_,_,_,log⟩ := run
  exact log.stays

theorem Recorded.normal (run : Recorded defs input cfg pick k es s) (end_ : s.1 ≠ .exit 70) : Normal es := by
  obtain ⟨_,_,_,log⟩ := run
  exact log.normal end_

theorem Recorded.returned (run : Recorded defs input cfg pick k es s) (end_ : s.1 = .done code seen) (p : Path) (point : Point) :
    handles p point es = joined p es := by
  have log := run.path p
  have no : atPath s p = none := ended (by rw [end_]; rfl)
  rw [no] at log
  exact log.reclaimed (run.normal (by simp [end_])) point

end Vive.C.Service.Body.Scheduling.Threads
