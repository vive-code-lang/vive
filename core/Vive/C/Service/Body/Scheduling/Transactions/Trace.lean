-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Transactions.Replay
import Vive.C.Service.Body.Scheduling.Recording
import Vive.C.Service.Body.Scheduling.Starting.Execution

/-!
# Transaction evidence at every generated worker prefix

Read the selected effects in chronological order. For any lane
and creation stream, the precise task reached at the prefix is
the same task as in the native driver. The ledger begins with
zero applied submissions and a null receipt.
-/
namespace Vive.C.Service.Body.Scheduling.Transactions

open Vive.Runtime.Service (RunOptions)

open Starting (Decisions)
abbrev Trace := Recording.Trace mark

theorem Trace.ledger (flow : Trace defs cfg .either ticks i n s es t)
    (ok : Resolves defs cfg .either (monitor defs) bound s) :
    Ledger (users defs) cfg (view s.2) es (view t.2) := by
  induction flow with
  | empty | done => exact .done (sound ok.invariant).1
  | step _ first _ ih =>
    obtain ⟨valid,rule⟩ := sound ok.invariant
    obtain ⟨held,wire,fresh⟩ := rule _ _ _ _ first
    obtain ⟨u,seen,next⟩ := ok.tick _
    cases Option.some.inj (seen.symm.trans first)
    have more := ih next
    rw [wire] at more
    exact .next valid held fresh more

def Recorded (defs : Definitions) (input : Inputs) (cfg : RunOptions) (choose : Decisions) (k : Nat) (es : List Mark) (s : State) :=
  ∃ a, defs.start input = some a ∧ Trace defs cfg .either (packed ∘ choose) 0 k (bootAt .effect a) es s ∧
    Ledger (users defs) cfg {} es (view s.2)

theorem records (ok : Examined defs cfg main (monitor defs) bound .effect .either) (choose : Decisions) (k : Nat) :
    ∃ es s, Starting.run defs cfg main choose k = some s ∧ Recorded defs main.input cfg choose k es s := by
  obtain ⟨a,init,cert⟩ := ok
  obtain ⟨es,s,flow⟩ := Recording.points mark (ticks := packed ∘ choose) cert 0 k
  have log := Trace.ledger flow cert
  change Ledger _ _ (view a.world) _ _ at log
  rw [start init] at log
  exact ⟨es,s,by rw [←Starting.encoded,from_boot init,flow.visited],a,init,flow,log⟩

end Vive.C.Service.Body.Scheduling.Transactions
