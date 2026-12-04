-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Walk

/-!
# Ordering the release, acquire and report in a native prefix

Any unprotected read follows a successful acquire in its own
thread, which follows the unique first publication. Intervening
worker turns belong to different subtrees. The value is still
installed when the read actually executes.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

theorem Receipt.rendezvous {read : Mark} (r : Receipt s (past ++ read::tail) t) (at_ : read.cmd = .read) :
    ∃ n prior acq peers, past = prior ++ acq::peers ∧ (∃ pub ∈ prior, pub.wake = some n) ∧
      acq.lane = read.lane ∧ acq.acquired = some n ∧ (∀ e ∈ peers, diverges read.lane e.lane) ∧
      read.before.first = some n := by
  have order : Ordered (tail.reverse ++ read::past.reverse) := by
    simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using r.ledger.ordered
  obtain ⟨n,value,grant⟩ := order.read at_
  obtain ⟨xs,acq,ys,eq,away,same,got,pub,found,hit⟩ := grant.events
  have forward := congrArg List.reverse eq
  refine ⟨n,ys.reverse,acq,xs.reverse,by simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using forward,
    ⟨pub,by simpa using found,hit⟩,same,got,by simpa using away,value⟩

theorem Receipt.once (r : Receipt s es t) : (es.filter fun e => e.cmd == .read).length ≤ 1 := by
  simpa using r.ledger.unique

def Recorded (defs : Definitions) (input : Inputs) (cfg : Vive.Runtime.Service.RunOptions)
    (ticks : Nat → Nat) (k : Nat) (events : List Mark) (s : State) (how : Starts := true) :=
  ∃ a, defs.start input = some a ∧ Trace defs cfg how ticks 0 k (bootAt .effect a) events s ∧
    Receipt (bootAt .effect a) events s

end Vive.C.Service.Body.Scheduling.Publishing
