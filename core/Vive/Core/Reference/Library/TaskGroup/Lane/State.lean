-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Spec
import Vive.Core.Reference.Library.TaskGroup.Claim.Certificate
import Vive.Core.Reference.Library.SharedCell.Edit.Slots
import Vive.Core.Reference.Library.Cancellation.Provider
import Vive.Core.Reference.Library.Dialogue.Guarantee

/-! A lane owns one share in the job queue and one clone of the
    cancellation token. Its callbacks can change private storage
    while preserving the reservation arena. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Provider (Oracle)
open Machine (Stop)
open SharedCell (handle guardValue acquired restored)
open Claim (Request view)
open Cancellation (packed)
open Dialogue (Target)

structure Handles where
  queue : UInt64
  token : UInt64

def Handles.args (id : Handles) (pool : Nat) : Slots :=
  #[some (handle id.queue),some (view pool),packed id.token]

def lockArgs (id : Handles) : Slots := #[some (handle id.queue),none,none]
def tokenArgs (id : Handles) : Slots := #[packed id.token]
def unlockArgs (id : Handles) (jobs : Value) : Slots := #[some (guardValue id.queue),some jobs,none]
def workArgs (job : Value) : Slots := #[some job,none,none]
def worked (ok : Bool) (v : Value) : Slots := if ok then #[none,some v,none] else #[none,none,some v]

def outcome (ok : Bool) (v : Value) := Value.record [.word (if ok then 0 else 1),v]

def submission (id : Handles) (r : Request) (ok : Bool) (v : Value) : Slots :=
  #[some (handle id.queue),some (view r.pool),packed id.token,some (view r.pool),word r.index,some (outcome ok v)]

def advance (r : Request) (ok : Bool) (v : Value) (m : Memory) : Request :=
  {r with jobs := r.jobs.pop, memory := settle m r.pool r.index (outcome ok v),
          fits := by simp only [Array.size_pop]; have := r.fits; omega}

def ReturnsAs (stop : Stop) (ok : Bool) (expected : Slots) :=
  ∃ raw, stop = .returned ok raw ∧ Prefix expected raw

abbrev Callback := RunPolicy → Value → Memory → Bool → Value → Memory → Prop

/-- The service laws admit arbitrary host representations. Free identifies
    both the queue contents and the cancellation state. Busy holds between
    acquisition and release, while the claimed prefix is local to the lane. -/
structure Services (b : Bindings) (p : Checked) (oracle : Oracle σ) (id : Handles)
    (free : Value → Bool → σ → Prop) (act : Callback) where
  valid : Value → Prop
  busy : Bool → σ → Prop
  lock : ∀ {jobs flag h policy m stop mem k}, free jobs flag h →
    b.lock.invoke p policy oracle (lockArgs id) m h stop mem k →
      ReturnsAs stop true (acquired id.queue jobs) ∧ busy flag k ∧ mem = m
  check : ∀ {flag h policy m stop mem k}, busy flag h →
    b.check.invoke p policy oracle (tokenArgs id) m h stop mem k →
      ReturnsAs stop (!flag) (tokenArgs id) ∧ busy flag k ∧ mem = m
  claim : ∀ (r : Request) {h stop mem k},
    b.claim.invoke p r.policy oracle r.args r.memory h stop mem k →
      ReturnsAs stop r.ok r.outputs ∧ mem = r.final ∧ k = h
  unlock : ∀ {jobs flag h policy m stop mem k}, busy flag h →
    b.unlock.invoke p policy oracle (unlockArgs id jobs) m h stop mem k →
      ReturnsAs stop true (restored id.queue) ∧ free jobs flag k ∧ mem = m
  work : ∀ {job h policy m stop mem k}, valid job →
    b.work.invoke p policy oracle (workArgs job) m h stop mem k →
      ∃ ok v, ReturnsAs stop ok (worked ok v) ∧ act policy job m ok v mem ∧ mem.arenas = m.arenas ∧ k = h
  request : ∀ {jobs flag h policy m stop mem k}, free jobs flag h →
    b.request.invoke p policy oracle (tokenArgs id) m h stop mem k →
      ReturnsAs stop true (tokenArgs id) ∧ free jobs true k ∧ mem = m

def Accepts (valid : Value → Prop) (r : Request) := ∀ (i : Nat) v, r.jobs[i]? = some v → valid v

theorem Accepts.last (s : Accepts valid r) (got : r.ok) : valid r.item :=
  s _ _ (Request.account got).2.1

theorem Accepts.next (s : Accepts valid r) : Accepts valid (advance r ok v m) := by
  intro i x at_
  rw [advance,Array.getElem?_pop] at at_
  split at at_
  · exact s _ _ at_
  · cases at_

def ended (r : Request) (flag : Bool) := flag = true ∨ r.ok = false

structure Answer (act : Callback) (r : Request) (ok : Bool) (result : Value) (after : Memory) : Prop where
  claimed : r.ok
  work : act r.policy r.item r.final ok result after
  arenas : after.arenas = r.final.arenas

inductive Round (id : Handles) (free : Value → Bool → σ → Prop) (act : Callback)
    (r : Request) : Bool → Stop → Memory → σ → Prop where
  | finish (why : ended r flag) (queue : free r.original flag k) :
    Round id free act r flag (.returned true (id.args r.pool)) r.memory k
  | accepted (job : Answer act r ok result m) (queue : free r.rest (!ok) k) :
    Round id free act r false (.returned false (submission id r ok result)) m k

end Vive.Core.Reference.Library.TaskGroup.Lane
