-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Pass
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Exposure
import Vive.Core.Reference.Library.Dialogue.Scheduled.Dispatch

/-! A dispatcher retains both handles before its fork and
    retires them after the join. A denied fork discharges
    the handles before starting a single fallback lane. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.Hosted (Driver)
open Dialogue (Env Method)
open Dialogue.Scheduled (Route Needs Summary return_ prior call)
open Vive.Memory (Interleave)
open Workers (Bindings First actual half)
variable {l : Workers.Linked prog p q} {u : Scope} {d : Driver σ}

def fork (b : Bindings) : Route := .dispatch b.recurse b.recurse
  (Workers.args 2 (.word (.ref (Workers.left 2)))) (Workers.args 2 (.word (.ref (Workers.right 2))))
  (.of (b.returned 2 true)) (.of (b.returned 2 false))

def divide (b : Bindings) : Route :=
  let next := Route.call b.shareToken (Workers.copy 1 2) Workers.retain (fork b) (fork b)
  .call b.clone (Workers.copy 0 0) Workers.retain next next

def route (b : Bindings) : Route := .branch Workers.multiple (divide b) (.of (b.fallback 0))

structure Team (l : Workers.Linked prog p q) where
  methods : Methods l
  pass : Pass l.lane
  plan : Summary observe p q (Workers.inputs 0) return_
  same : plan.route = route l.bindings

def team? (l : Workers.Linked prog p q) : Option (Team l) := do
  let r ← Dialogue.Scheduled.summarize? quiet l.bindings.script.ports p q (Workers.inputs 0)
    (fun next pc s => Dialogue.Scheduled.terminal pc s <|> Dialogue.Scheduled.dispatch (fun _ _ _ => rfl) next pc s)
  if h : r.route = route l.bindings then
    some ⟨←dispatch? l,←pass? l.lane,r,h⟩
  else none

structure Supplies (l : Workers.Linked prog p q) (id : Lane.Handles) (d : Driver σ) extends Answers l.lane id d where
  retain : SharedCell.Operation.retain.answers (oracle d) id.queue (.word 0)
  release : SharedCell.Operation.release.answers (oracle d) id.queue (.word 0)

variable {id : Lane.Handles}

def retain (id : Lane.Handles) := [Mark.retain id.queue,.atomic (.cloned id.token)]
def retire (id : Lane.Handles) := [Mark.atomic (.released id.token),.release id.queue]

inductive TeamLog (f : Method p dst) (id : Lane.Handles) (policy : RunPolicy) (pool : Nat) : UInt64 → List Mark → Prop
  | single (small : ¬ 1 < n) (one : LaneLog f id policy pool xs) : TeamLog f id policy pool n xs
  | denied (many : 1 < n) (one : LaneLog f id policy pool xs) :
    TeamLog f id policy pool n (retain id ++ retire id ++ xs)
  | forked (many : 1 < n) (left : TeamLog f id policy pool (half n) xs)
      (right : TeamLog f id policy pool (n-half n) ys) (order : Interleave xs ys merged) :
    TeamLog f id policy pool n (retain id ++ merged ++ retire id)

theorem honest_retain : Honest f (retain id) := by simp [Honest,Proper,retain]
theorem honest_retire : Honest f (retire id) := by simp [Honest,Proper,retire]

theorem TeamLog.honest (ran : TeamLog f id policy pool count log) : Honest f log := by
  induction ran with
  | single _ one => exact one.honest
  | denied _ one => exact (honest_retain.append honest_retire).append one.honest
  | forked _ _ _ order ih ih' => exact (honest_retain.append (Honest.interleave order ih ih')).append honest_retire

abbrev Sees (d : Driver σ) (p : Checked) (policy : RunPolicy) (r : Route) (e : Env)
    (post : Dialogue.Scheduled.Post Mark) (except : Dialogue.Scheduled.Exception Mark) :=
  Needs (Dialogue.Scheduled.calls observe d p policy) r e post except

def Visited (l : Workers.Linked prog p q) (u : Scope) (d : Driver σ) (policy : RunPolicy) (pool : Nat) (n : UInt64) :=
  ∀ log tag out, run d p policy q (actual u pool n) log tag out →
    tag = true ∧ Prefix (actual u pool n) out ∧ TeamLog l.lane.method u.id policy pool n log

def Probed (l : Workers.Linked prog p q) (u : Scope) (d : Driver σ) (policy : RunPolicy) (pool : Nat) (n : UInt64) :=
  ∀ log tag out, run d p policy q (actual u pool n) log tag out → Disrupted l.lane.method u.id d log ∨
    tag = true ∧ Prefix (actual u pool n) out ∧ TeamLog l.lane.method u.id policy pool n log

theorem recursive (l : Workers.Linked prog p q) (self_ : Machine.findProc p q.decl.name = .ok q) : Dialogue.Scheduled.calls observe d p policy l.bindings.recurse args log ok out ↔
    run d p policy q args log ok out := by
  simp only [Workers.Linked.bindings,l.body.identity,Dialogue.Scheduled.calls,self_,Except.ok.injEq,exists_eq_left']

end Vive.Core.Reference.Library.TaskGroup.Scheduled
