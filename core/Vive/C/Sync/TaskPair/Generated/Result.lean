-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Launch

/-! Characterize the complete set of returned status, word and journal observations, including every finite number of clear polls. A concrete selector realizes each admitted journal, and fairness is sufficient for completion. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}

def pops (arg : UInt64) (a : Option UInt64) (start_ : Bool) :=
  if a.isSome && start_ then (Phase.start (zero arg)).need else []

theorem expected_some : (expected c arg a start_ ss h).isSome ↔ (pops arg a start_).Sublist ss := by
  unfold expected pops
  split
  · simp [launched,phase,keys,Phase.completed]
  · simp

theorem expected_result (end_ : expected c n a start_ ss h = some result_) :
    ∃ i, result_ = answer n (c.answer n a start_) (history n a start_ i) h := by
  unfold expected at end_
  split at end_
  · rename_i yes
    obtain ⟨ok,rfl⟩ := Bool.and_eq_true_iff.mp yes
    cases a
    · contradiction
    · unfold launched at end_
      split at end_
      · rename_i done_
        change (Phase.after_ (Phase.start (zero n)) ss).finished = true at done_
        obtain ⟨i,eq⟩ := Phase.result done_
        refine ⟨i,?_⟩
        cases end_
        simp [Config.answer,log,keys,history,script,phase,eq]
      · contradiction
  · exact ⟨0,Option.some.inj end_.symm⟩

theorem choose (c : Config) (n : UInt64) (a : Option UInt64) (started : Bool) (i : Nat) (h : Heap) :
    expected c n a started (Phase.choose (zero n) i) h = some (answer n (c.answer n a started) (history n a started i) h) := by
  cases a <;> cases started <;> try rfl
  obtain ⟨end_,ls⟩ := Phase.realization (zero n) i
  simp [expected,Config.answer,launched,log,keys,history,script,phase,end_,ls]

variable (pl : Plan p sym c) (lib : Atomic.Checked text) (fit : bound p ≤ n) (free : Fresh h a)
include pl lib fit free

theorem Plan.finished : (run p n text sym arg a started ss h).isSome ↔ (pops arg a started).Sublist ss := by
  rw [pl.result lib fit free]; exact expected_some

theorem Plan.returns (got : run p n text sym arg a started ss h = some out) :
    ∃ i, out = answer arg (c.answer arg a started) (history arg a started i) h := by
  rw [pl.result lib fit free] at got; exact expected_result got

theorem Plan.realizes (args : UInt64) (started : Bool) (i : Nat) :
    run p n text sym args a started (Phase.choose (zero args) i) h =
      some (answer args (c.answer args a started) (history args a started i) h) := by
  rw [pl.result lib fit free]; exact choose ..

theorem Plan.fair (order : Joined.Fair sequence) :
    ∃ len i, run p n text sym arg a started (Joined.selection sequence t len) h =
      some (answer arg (c.answer arg a started) (history arg a started i) h) := by
  obtain ⟨k,done_⟩ := order.supplies (pops arg a started) t
  have finished := (pl.finished lib fit free).mpr done_
  obtain ⟨u,ok⟩ := Option.isSome_iff_exists.mp finished
  obtain ⟨i,rfl⟩ := pl.returns lib fit free ok
  exact ⟨k,i,ok⟩

end Vive.C.Sync.TaskPair.Generated
