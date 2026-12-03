-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Total
import Vive.Compiler.Correspondence.Scheduling.Execute
import Vive.Core.Reference.Interleaving.Execution

/-! The source and linked graphs can be compared under the very same
    schedule when each reachable instruction takes a corresponding step.
    Compare returned slots and all scheduler data, including observations
    inside a worker or on a pending join. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference Interleaving

def observation (v : Scheduler.Task × σ) := (snapshot v.1,v.2)

theorem Advance.observe {σ : Type} {x y : Result (Scheduler.Task × σ)}
    (both : Advance p names Eq x y) : x.map observation = y.map observation :=
  both.projection observation observation fun _ _ h => Prod.ext h.1.snapshot_eq h.2

theorem run (cert : Certificate p q root) (pair : Tasks p cert.scope a b) :
    Advance p cert.scope Eq (Schedule.run p cfg policy a w ticks) (Schedule.run q cfg policy b w ticks) := by
  induction ticks generalizing w a b with
  | nil => exact ⟨pair,rfl⟩
  | cons i rest ih =>
    unfold Schedule.run
    apply (step cert pair).bind
    rintro ⟨_,x⟩ ⟨_,y⟩ ⟨trees,eq⟩
    change x = y at eq
    subst y
    exact ih trees

theorem start (cert : Certificate p q root pace) (one : p.findProc? root = some a)
    (two : q.findProc? root = some b) :
    Tasks p cert.scope (Execution.start a args banks) (Execution.start b args banks) := by
  have site := cert.root one two
  unfold Execution.start
  rw [site.header.capabilities]
  exact site.start _ _ _

theorem schedule (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    (Schedule.run p cfg policy (Execution.start a args banks) w ticks).map observation =
      (Schedule.run q cfg policy (Execution.start b args banks) w ticks).map observation :=
  (run cert (start cert one two)).observe

/-- Choices may depend on a worker's identity and observable frame
    data. Corresponding dispatches then make the same decision. -/
def admit (policy : Nat → Worker → Bool) (tick : Nat) (a : Scheduler.Activation) := policy tick (worker a)

theorem admitted (c : Certificate p q root pace) (policy : Nat → Worker → Bool) (tick : Nat) :
    Policies c (admit policy tick) (admit policy tick) :=
  fun _ _ h _ => congrArg (policy tick) h.worker_eq

/-- Even while a provider is waiting, both graphs have the same
    observations, world and host at the end of every common schedule. -/
theorem hosted (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies cert first second Eq) (policyOf : Nat → Worker → Bool) :
    (Hosted.run first p cfg policy (Execution.start a args banks) (w,s) ticks (admit policyOf)).map observation =
      (Hosted.run second q cfg policy (Execution.start b args banks) (w,s) ticks (admit policyOf)).map observation := by
  have both := hostedRun (w := w) (cfg := cfg) (policy := policy) (ticks := ticks)
    (start (args := args) (banks := banks) cert one two) (s := s) rfl replies (admitted cert policyOf)
  exact both.projection observation observation fun _ _ h => Prod.ext h.1.snapshot_eq (Prod.ext h.2.1 h.2.2)

/-- Observe the state after every productive visit of the stock
    scheduler. A repeated provider poll is a productive visit. -/
def stockTrace (p : Checked) (q : CheckedProc) (args : Slots) (banks : Array System.Row)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (w : Scheduler.World) :=
  recording (stock p cfg policy) (Execution.start q args banks) w

def hostedTrace (d : Hosted.Driver σ) (p : Checked) (q : CheckedProc) (args : Slots) (banks : Array System.Row)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (allow : Nat → Worker → Bool)
    (s : Scheduler.World × σ) :=
  recording (driven d p cfg policy (admit allow)) (Execution.start q args banks) s

variable {p q : Checked} {root : String}

theorem stock_clock (c : Certificate p q root) (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    stockTrace p a args banks cfg policy w ticks = stockTrace q b args banks cfg policy w ticks :=
  ((start c one two).clock rfl (fun _ _ h => h) (stock_handlers c) ticks).observe (fun _ _ h => h)

private theorem identical {σ : Type} (s t : Scheduler.World × σ) (h : States Eq s t) : id s = id t :=
  Prod.ext h.1 h.2

theorem hosted_clock (c : Certificate p q root) (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies c first second Eq) :
    hostedTrace first p a args banks cfg policy allow s ticks = hostedTrace second q b args banks cfg policy allow s ticks :=
  ((start c one two).clock ⟨rfl,rfl⟩ identical (driven_handlers replies (admitted c allow)) ticks).observe identical

private theorem stock_matches (c : Certificate p q root mode) (one : p.findProc? root = some a)
    (two : q.findProc? root = some b) :
    Replays (stockTrace p a args banks cfg policy w) (stockTrace q b args banks cfg policy w) :=
  (start c one two).replay rfl (fun _ _ h => h) (stock_handlers c)

/-- Retiming preserves the tick and the worker path of each action,
    the observed results throughout the tree, and the final outcome. -/
theorem stock_equivalent (c : Certificate p q root mode) (one : p.findProc? root = some a)
    (two : q.findProc? root = some b) :
    Equivalent (stockTrace p a args banks cfg policy w) (stockTrace q b args banks cfg policy w) :=
  ⟨stock_matches c one two,stock_matches c.reverse two one⟩

private theorem hosted_matches (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies c first second Eq) :
    Replays (hostedTrace first p a args banks cfg policy allow s) (hostedTrace second q b args banks cfg policy allow s) :=
  (start c one two).replay ⟨rfl,rfl⟩ identical (driven_handlers replies (admitted c allow))

/-- Provider waits, cancellation polls and both launch decisions
    remain visible. Each intervening jump repeats or omits a tick. -/
theorem hosted_equivalent (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies c first second Eq) :
    Equivalent (hostedTrace first p a args banks cfg policy allow s) (hostedTrace second q b args banks cfg policy allow s) :=
  ⟨hosted_matches c one two replies, hosted_matches c.reverse two one replies.reverse⟩

/-- A live worker tree can continue indefinitely along some schedule on
    one graph exactly when it can on the other. An inserted finite chain
    of silent jumps cannot by itself account for a divergent run. -/
theorem stock_diverges (c : Certificate p q root mode) (one : p.findProc? root = some a)
    (two : q.findProc? root = some b) :
    Diverges (stock p cfg policy) (Execution.start a args banks,w) ↔
      Diverges (stock q cfg policy) (Execution.start b args banks,w) :=
  ⟨fun run => (start c one two).infinite run rfl (stock_handlers c),
    fun run => (start c.reverse two one).infinite run rfl (stock_handlers c.reverse)⟩

/-- Unbounded provider waits are among the possible live histories.
    No fairness assumption restricts the scheduler choices. -/
theorem hosted_diverges (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies c first second Eq) :
    Diverges (driven first p cfg policy (admit allow)) (Execution.start a args banks,s) ↔
      Diverges (driven second q cfg policy (admit allow)) (Execution.start b args banks,s) :=
  ⟨fun run => (start c one two).infinite run ⟨rfl,rfl⟩ (driven_handlers replies (admitted c allow)),
    fun run => (start c.reverse two one).infinite run ⟨rfl,rfl⟩
      (driven_handlers replies.reverse (admitted c.reverse allow))⟩

theorem stock_total (c : Certificate p q root mode) (one : p.findProc? root = some a)
    (two : q.findProc? root = some b) :
    Total (stock p cfg policy) post (Execution.start a args banks) w ↔
      Total (stock q cfg policy) post (Execution.start b args banks) w :=
  total_equivalent (stock_equivalent c one two) (stock_diverges c one two)

/-- Every visit succeeds and every schedule reaches the requested
    terminal postcondition on one graph exactly when it does on the
    other. The postcondition can inspect the entire final world and host. -/
theorem hosted_total (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (replies : Replies c first second Eq) :
    Total (driven first p cfg policy (admit allow)) post (Execution.start a args banks) s ↔
      Total (driven second q cfg policy (admit allow)) post (Execution.start b args banks) s :=
  total_equivalent (hosted_equivalent c one two replies) (hosted_diverges c one two replies)

end Vive.Compiler.Correspondence.Scheduling
