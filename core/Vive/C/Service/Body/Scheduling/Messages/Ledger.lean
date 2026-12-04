-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Messages.Edges
import Vive.C.Service.Body.Scheduling.Recording
import Vive.C.Service.Body.Scheduling.Starting.Execution

/-!
# FIFO mutex histories of real generated workers

Project each effect turn to its optional mutex invocation. The
executed C helper bodies form a legal lock history, including
condition waits, across any independent startup and lane choices.
-/
namespace Vive.C.Service.Body.Scheduling.Messages

open Vive.Runtime.Service (RunOptions)

open Runtime.Mutex (Event History)

abbrev Trace (mode : Bool) (defs : Definitions) (cfg : RunOptions) := Recording.Trace (mark mode cfg.channelIO) defs cfg

def invoked (es : List (Option Event)) := es.filterMap id

def Ledger (files : Runtime.Files) (mode : Bool) (s : Runtime.Queue) (es : List (Option Event)) (t : Runtime.Queue) :=
  History files mode .channel (project mode s) (invoked es) (project mode t) ∧ ∀ e ∈ invoked es, e.answer.isOk

theorem Ledger.realizes (ok : Ledger files mode s es t) :
    ∃ lanes, Runtime.Mutex.Trace files mode .channel lanes (.vacant (project mode s)) (invoked es) (.vacant (project mode t)) :=
  ok.1.realizes ok.2

theorem Trace.ledger (h : Runtime.Certificate files mode) (flow : Trace mode defs cfg .either ticks i n s es t)
    (ok : Resolves defs cfg .either (monitor defs) bound s) :
    Ledger files mode (view s.2) es (view t.2) := by
  induction flow with
  | empty | done => exact ⟨.nil,by simp [invoked]⟩
  | @step s i t k es z _ first _ ih =>
    have one := edge mode ok.invariant first
    obtain ⟨u,seen,next⟩ := ok.tick _
    cases Option.some.inj (seen.symm.trans first)
    obtain ⟨history,normal⟩ := ih next
    have after := one.2
    cases call : markAt mode s (s.1.route ((Starts.either.select (ticks i)).1)) cfg.channelIO with
    | none =>
      rw [call] at after
      rw [after] at history
      simpa only [Ledger,mark,call,invoked,List.filterMap_cons,id_eq,target] using And.intro history normal
    | some e =>
      obtain ⟨rule,before⟩ := parsed h call
      rw [call] at after
      rw [after] at history
      simp only [Ledger,mark,call,invoked,List.filterMap_cons,id_eq]
      refine ⟨.cons rule before history,?_⟩
      intro ev mem
      rcases List.mem_cons.mp mem with rfl | hit
      · exact one.normal call
      · exact normal _ hit

def Recorded (files : Runtime.Files) (mode : Bool) (defs : Definitions) (input : Inputs) (cfg : RunOptions)
    (choose : Starting.Decisions) (k : Nat) (es : List (Option Event)) (s : State) :=
  ∃ a, defs.start input = some a ∧ Trace mode defs cfg .either (packed ∘ choose) 0 k (bootAt .effect a) es s ∧
    Ledger files mode (initial input) es (view s.2)

theorem records (h : Runtime.Certificate files mode) (ok : Examined defs cfg main (monitor defs) bound .effect .either)
    (choose : Starting.Decisions) (k : Nat) :
    ∃ es s, Starting.run defs cfg main choose k = some s ∧ Recorded files mode defs main.input cfg choose k es s := by
  obtain ⟨a,init,cert⟩ := ok
  obtain ⟨es,s,flow⟩ := Recording.points (mark mode cfg.channelIO) (ticks := packed ∘ choose) cert 0 k
  have log := Trace.ledger h flow cert
  change Ledger _ _ (view a.world) _ _ at log
  rw [start init] at log
  exact ⟨es,s,by rw [←Starting.encoded,from_boot init,flow.visited],a,init,flow,log⟩

theorem Ledger.broadcast (h : Runtime.Certificate files mode) (log : Ledger files mode s es t)
    (after : invoked es = past ++ wait::later) (parked : wait.answer = .ok .waiting)
    (ready : Runtime.Mutex.asleep .channel wait.call.code wait.call.input (project mode t) = false) :
    ∃ e ∈ later, Runtime.Mutex.Notified .channel e := by
  have hist := log.1
  rw [after] at hist
  exact hist.awakened h parked ready

end Vive.C.Service.Body.Scheduling.Messages
