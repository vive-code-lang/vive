-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Boundary

/-! The synchronization history of a single pass. Its check is
    inside the critical section. Work and publication follow
    unlock, with a token request preceding a failing result. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval Observe Selection)
open Interleaving.Hosted (Driver)
open Dialogue (Exchange)
variable {d : Driver σ}

open Dialogue (Method)
open Claim (Request)
open Lane (Handles Accepts suitable)
variable {f : Method p dst}

def takeArgs (id : Handles) (r : Request) (w : UInt64) : List Mark :=
  [.acquired id.queue r.original,.atomic (.load id.token w)]

def began (id : Handles) (r : Request) := takeArgs id r 0 ++ [.claim r.pool r.index true,.returned id.queue r.rest]
def signal (id : Handles) (ok : Bool) : List Mark := if ok then [] else [.atomic (.set id.token)]
def performing (id : Handles) (r : Request) (ok : Bool) := began id r ++ signal id ok

inductive Skipped (r : Request) : UInt64 → List Mark → Prop
  | cancelled (set_ : w ≠ 0) : Skipped r w []
  | empty (no : r.more = false) : Skipped r 0 []
  | refused (more : r.more) : Skipped r 0 [.claim r.pool r.index false]

def stopped (id : Handles) (r : Request) (w : UInt64) (xs : List Mark) :=
  takeArgs id r w ++ xs ++ [.returned id.queue r.original]

def Valid (f : Method p dst) (v : Value) := ∃ r : Request, r.original = v ∧ Accepts (suitable f) r

theorem Valid.within (h : Valid f v) (policy : RunPolicy) (pool : Nat) :
    ∃ r : Request, r.policy = policy ∧ r.pool = pool ∧ r.original = v ∧ Accepts (suitable f) r := by
  obtain ⟨r,eq,shape⟩ := h
  exact ⟨{r with policy,pool},rfl,rfl,eq,shape⟩

theorem Valid.rest {r : Request} (h : Valid f r.original) : Valid f r.rest := by
  obtain ⟨t,eq,shape⟩ := h
  obtain ⟨cap,jobs⟩ := Value.buffer.inj eq
  refine ⟨Lane.advance t true (.word 0) {},?_,shape.next⟩
  simp only [Lane.advance,Request.original,Request.rest,cap,jobs]

inductive Round (f : Method p dst) (id : Handles) : RunPolicy → Nat → List Mark → Bool → Slots → Prop
  | done {r : Request} (valid : Valid f r.original) (skip : Skipped r w xs) :
    Round f id r.policy r.pool (stopped id r w xs) true (id.args r.pool)
  | work {r : Request} (valid : Valid f r.original) (has : r.more) (task : Computed f r.policy r.item ok v) :
    Round f id r.policy r.pool (performing id r ok) false (Lane.submission id r ok v)

def delivered (id : Handles) (r : Request) (ok : Bool) (v : Value) :=
  performing id r ok ++ [.fill r.pool r.index (Lane.outcome ok v)]

/-- Across passes the shared queue may change. Each critical section
    uses the value transferred in its own successful lock response. -/
inductive LaneLog (f : Method p dst) (id : Handles) : RunPolicy → Nat → List Mark → Prop
  | done {r : Request} (valid : Valid f r.original) (skip : Skipped r w xs) : LaneLog f id r.policy r.pool (stopped id r w xs)
  | work {r : Request} (valid : Valid f r.original) (has : r.more) (task : Computed f r.policy r.item ok v) (rest : LaneLog f id r.policy r.pool xs) :
    LaneLog f id r.policy r.pool (delivered id r ok v ++ xs)

/-- Only the lane's own key and completed replies are constrained. -/
structure Answers (l : Lane.Linked prog p q) (id : Handles) (d : Driver σ) : Prop where
  published : Publication p d
  lock : take_.answers (oracle d) id.queue (.word 0)
  unlock : ∀ v, SharedCell.Operation.unlock.answers (oracle d) id.queue v
  queue : ∀ v, Loaded d id.queue v → Valid l.method v

abbrev Follows (d : Driver σ) (p : Checked) (policy : RunPolicy) (body : Dialogue.Script)
    (e : Dialogue.Env) (post : Dialogue.Scheduled.Post Mark) :=
  Dialogue.Scheduled.Needs (Dialogue.Scheduled.calls observe d p policy) (.of body) e post

end Vive.Core.Reference.Library.TaskGroup.Scheduled
