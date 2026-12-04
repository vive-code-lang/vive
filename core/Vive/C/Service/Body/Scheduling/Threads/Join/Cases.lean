-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Abort
import Vive.C.Service.Body.Scheduling.Threads.Selection

/-!
# Completed and parked join calls

A waiting caller has returned from its local arm, so selection
cannot continue that arm. A worker response has the same state
with explicit wait issuance and with the normalized join step.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

theorem CanCall.parked (ok : CanCall (atPath s p) h) :
    ∃ (scope : Scope) (result : Result) (peer : Task), s.1.locate p = some (.joined scope (.done result.code result.local_) peer) ∧
      holding s p scope = h ∧ ∀ i, scope.pickLeft (.done result.code result.local_) peer i = false := by
  obtain ⟨e,mem,key⟩ := Option.map_eq_some'.mp ok.owner
  obtain ⟨scope,l,r,at_,rfl⟩ := site mem
  have got := ok.done
  rw [mem] at got
  cases l <;> try contradiction
  rename_i code seen
  exact ⟨scope,Result.mk code seen,r,at_,key,fun _ => rfl⟩

def Delivered (defs : Definitions) (cfg : Vive.Runtime.Service.RunOptions) (main : Wrapper) (pick : Starting.Decisions)
    (n : Nat) (w : Worker) :=
  ∃ s b, Process defs cfg main pick n s b ∧ Scheduling.result main.input.slots.length s = some w

theorem returns (ok : Examined defs cfg main (monitor defs) budget .effect .either) :
    Delivered defs cfg main pick n w ↔ (driver defs pick .effect).worker cfg main.input n = some w := by
  change _ ↔ (Starting.run defs cfg main pick n).bind _ = some w
  constructor
  · rintro ⟨s,_,ran,out⟩
    rw [ran.projects]
    exact out
  · intro hit
    obtain ⟨s,seen,answer⟩ := Option.bind_eq_some.mp hit
    obtain ⟨b,ran⟩ := (exact_ ok).mpr seen
    exact ⟨s,b,ran,answer⟩

end Vive.C.Service.Body.Scheduling.Threads.Join
