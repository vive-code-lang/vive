-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Typed.Supply
import Vive.C.Sync.Carried.Typed.Journal

/-! Construct the typed host choices from the same finite mutex error count as the emitted method. The provider journal advances once per received reply, including every earlier refused lock call. These refusals retain the original table and reservation balance. -/
namespace Vive.C.Sync.Carried.Typed

open Core.Reference Interleaving
open Core.Reference.Library
open SharedCell (Content world Cells atom share held key)
open Scheduler (World Activation)
open Segments (Clock span)
open Runtime (Installed driver)
open Adapter (Env Payload Fields)
variable {p : Core.Checked} {x : Sample} {r : Role} {d : Decision}

variable {lib : Installed text} {e : Runtime.Choices} {h k : Host}
variable {f : Ref p}
variable {s : Scenario} {old : Value} {j : Shared.External}

def picks (j : Shared.External) (until_ : Nat) : Services :=
  fun _ _ h => if h.past.length < until_ then {j with denied := true} else j

private theorem earlier (ok : Ready (.locked true refs) j x h old) (known : h.past.length < bound_) :
    ∃ k, Received x (.call (.lock true)) false lib (picks j bound_) h k ∧ k.heap = h.heap := by
  have eq : options x (.call (.lock true)) (picks j bound_) h = {j with denied := true} := by simp [options,picks,known]
  apply send (events := [.lock x.key j.actor true (some false)]) lib
  unfold call; rw [eq]
  exact .error ok.2 ok.1.1

private theorem repeats (ok : Ready (.locked true refs) j x h old) (budget : h.past.length + n = limit_) :
    Supplies (.locked true refs) lib (picks j limit_) j x h old n := by
  induction n generalizing h with
  | zero =>
    apply supplies (fun e => by cases e) _ ok
    simp [options,picks,←budget]
  | succ n ih =>
    obtain ⟨k,one,heap⟩ := earlier (lib := lib) (bound_ := limit_) ok (by omega)
    have ready : Ready (.locked true refs) j x k old := by unfold Ready; rw [heap]; exact ok
    obtain ⟨v,path,table⟩ := ih ready (by rw [one.length]; omega)
    have send_ : Serves lib (picks j limit_) x ⟨x.mem,h⟩ (.raw (.call (.lock true)) false) ⟨x.mem,k⟩ := ⟨rfl,one⟩
    exact ⟨v,.cons send_ path,by simpa only [expected,heap] using table⟩

theorem provided (ok : Ready s j x h old) (fund : Funded s.role s.decision x.policy x.mem) (n : Nat) :
    Supplies s lib (picks j (h.past.length + s.count n)) j x h old (s.count n) := by
  by_cases loop : s.retry
  · cases s <;> try contradiction
    rename_i w _
    cases w <;> try contradiction
    exact repeats ok rfl
  · have count : s.count n = 0 := by simp [Scenario.count,loop]
    rw [count]
    exact supplies fund (by simp [options,picks]) ok

end Vive.C.Sync.Carried.Typed
