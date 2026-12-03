-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Scheduling.Scope.Usage.Source
import ViveProofs.Scheduling.Workers
import ViveProofs.Scheduling.Copies.Run
import ViveProofs.Scheduling.Copies.Table
import ViveProofs.Scheduling.Manifest.Command
import ViveProofs.Scheduling.Admission
import ViveProofs.Scheduling.Lexical.Source
import ViveProofs.Scheduling.Lexical.Host.Owned.Diagnostic
import ViveProofs.Scheduling.Lexical.Host.Client
import ViveProofs.Scheduling.Lexical.Host.Cost
import ViveProofs.Scheduling.Lexical.Host.Guards.Linked
import ViveProofs.Scheduling.Fault
import Vive.Compiler.Correspondence.Scheduling
import Vive.Compiler.Correspondence.Tasks.History
import Vive.Compiler.Correspondence.Tasks.Ordinary

/-!
VC-008, VC-015. The Reference scheduler chooses a leaf using the
supplied tick. A parallel dispatch creates two workers together.
Their slots and grants return to the parent on one of four edges.
When a provider waits, the current activation stays live and the
driver may change its host state. The certificate below preserves
these observations under the same sequence of ticks.
-/
namespace ViveProofs.Scheduling
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Scheduling (observation output byLeaf admit)

/-- Compare the interpretation and the selected graph from a file,
    client or package query. A new or removed jump can change how many
    ticks a worker needs to execute an operation. -/
def check (s : Surface.Selected input src catalog root) (pace : Scheduling.Pace := .clock) :=
  Scheduling.certify s.whole.meaning s.graph root pace

/-- Obtain the source and linked workers of a successful query, with
    the certificate needed by `Scheduling.execute_replay`,
    `Scheduling.callable_replay` and `Scheduling.callable_total`. -/
theorem workers (s : Surface.Selected input src catalog root) (ran : (check s pace).isOk) :
    ∃ cert a b, check s pace = .ok cert ∧
      s.whole.meaning.findProc? root = some a ∧ s.graph.findProc? root = some b := by
  cases h : check s pace with
  | error _ => rw [h] at ran; contradiction
  | ok cert =>
    obtain ⟨a,b,left,right,_⟩ := cert.lookup root cert.entry
    exact ⟨cert,a,b,rfl,left,right⟩

/-- Correspondence under every finite schedule, including the built-in
    schedule at every fuel budget. Outputs retain the world and each
    worker's slots, stack data, banks and grants. -/
structure Agreement (source graph : Checked) (a b : CheckedProc) : Prop where
  execute : ∀ args grants cfg policy fuel m,
    (Scheduler.execute source a args grants cfg policy fuel m).map output =
      (Scheduler.execute graph b args grants cfg policy fuel m).map output
  schedule : ∀ args banks cfg policy w ticks,
    (Schedule.run source cfg policy (Execution.start a args banks) w ticks).map observation =
      (Schedule.run graph cfg policy (Execution.start b args banks) w ticks).map observation
  hosted : ∀ {σ : Type} driver policyOf args banks cfg policy w (s : σ) ticks,
    (Hosted.run (byLeaf driver) source cfg policy (Execution.start a args banks) (w,s) ticks
      (admit policyOf)).map observation =
    (Hosted.run (byLeaf driver) graph cfg policy (Execution.start b args banks) (w,s) ticks
      (admit policyOf)).map observation

/-- A successful reader gives the actual source and selected workers
    of this entry. At every common tick, their trees coincide after
    erasing the PCs and the locations in fault messages. Shared run
    options include cancellation, delivery and acknowledgment. -/
theorem checked (s : Surface.Selected input src catalog root) (ran : (check s).isOk) :
    ∃ a b, s.whole.meaning.findProc? root = some a ∧ s.graph.findProc? root = some b ∧
      Agreement s.whole.meaning s.graph a b := by
  obtain ⟨cert,a,b,_,left,right⟩ := workers s ran
  exact ⟨a,b,left,right,fun _ _ _ _ _ _ => Scheduling.execute cert left right,
    fun _ _ _ _ _ _ => Scheduling.schedule cert left right,
    fun driver allow _ _ _ _ _ _ _ => Scheduling.hosted cert left right (Scheduling.Replies.byLeaf cert driver) allow⟩

/-- When the public runner selects scheduled execution, comparison to
    the source's scheduler uses the same grants and instruction budget.
    The check on protocol handles is the runner's own admission step. -/
theorem Agreement.callable (agrees : Agreement source graph a b)
    (scheduled : graph.procs.any Capabilities.usesSchedule) (allowed : Capabilities.checkCallable graph = .ok ()) :
    let grants := Vive.Runtime.Service.Grants.ofEntry b.decl.capabilities.entry.model
    (Scheduler.execute source a args grants {} policy fuel m).map (fun r => (Link.outcome r.stop,r.memory)) =
      (Scheduler.callable graph b args policy fuel m).map (fun r => (Link.outcome r.1,r.2)) := by
  dsimp only
  let grants := Vive.Runtime.Service.Grants.ofEntry b.decl.capabilities.entry.model
  have eq := agrees.execute args grants {} policy fuel m
  simp only [Scheduler.callable,Scheduler.Engine.run,scheduled,Capabilities.checkCallableRoot_valid allowed,Bool.not_true,Bool.false_eq_true,if_false,pure_bind]
  cases left : Scheduler.execute source a args grants {} policy fuel m <;>
    cases right : Scheduler.execute graph b args grants {} policy fuel m <;>
    simp only [left,right,Except.map] at eq <;> try contradiction
  · cases eq; rfl
  · have h := congrArg (fun o => (o.outcome,o.memory)) (Except.ok.inj eq)
    exact congrArg Except.ok h

/-- Under either pace the two graphs permit exactly the same finite
    interleavings of worker actions. An event identifies the tick, path
    through nested joins, operation, and all resulting tree and host
    data. A failed visit keeps its preceding trace. The graphs also
    agree on the existence of an infinite sequence of live visits. -/
structure Interleavings (source graph : Checked) (a b : CheckedProc) : Prop where
  stock : ∀ args banks cfg policy w,
    Scheduling.Equivalent (Scheduling.stockTrace source a args banks cfg policy w)
      (Scheduling.stockTrace graph b args banks cfg policy w)
  hosted : ∀ {σ : Type} driver allow args banks cfg policy w (s : σ),
    Scheduling.Equivalent (Scheduling.hostedTrace (byLeaf driver) source a args banks cfg policy allow (w,s))
      (Scheduling.hostedTrace (byLeaf driver) graph b args banks cfg policy allow (w,s))
  stockInfinite : ∀ args banks cfg policy w,
    Scheduling.Diverges (Scheduling.stock source cfg policy) (Execution.start a args banks,w) ↔
      Scheduling.Diverges (Scheduling.stock graph cfg policy) (Execution.start b args banks,w)
  hostedInfinite : ∀ {σ : Type} driver allow args banks cfg policy w (s : σ),
    Scheduling.Diverges (Scheduling.driven (byLeaf driver) source cfg policy (admit allow))
      (Execution.start a args banks,(w,s)) ↔
    Scheduling.Diverges (Scheduling.driven (byLeaf driver) graph cfg policy (admit allow))
      (Execution.start b args banks,(w,s))

theorem Interleavings.total (h : Interleavings source graph a b) :
    Scheduling.Total (Scheduling.stock source cfg policy) post (Execution.start a args banks) w ↔
      Scheduling.Total (Scheduling.stock graph cfg policy) post (Execution.start b args banks) w :=
  Scheduling.total_equivalent (h.stock args banks cfg policy w) (h.stockInfinite args banks cfg policy w)

/-- A contract on the terminal values, held grants, banks, world and
    provider state holds under every schedule of the selected entry
    exactly when it holds under every schedule of its interpretation. -/
theorem Interleavings.hostedTotal (h : Interleavings source graph a b) :
    Scheduling.Total (Scheduling.driven (byLeaf driver) source cfg policy (admit allow))
      post (Execution.start a args banks) (w,s) ↔
    Scheduling.Total (Scheduling.driven (byLeaf driver) graph cfg policy (admit allow))
      post (Execution.start b args banks) (w,s) :=
  Scheduling.total_equivalent (h.hosted driver allow args banks cfg policy w s)
    (h.hostedInfinite driver allow args banks cfg policy w s)

/-- At the action pace, each original tick gives a finite sequence of
    the same tick in the other schedule. Only jumps are absorbed. A
    provider wait and a visit to a ready join each retain their tick. -/
theorem interleavings (s : Surface.Selected input src catalog root) (ran : (check s pace).isOk) :
    ∃ a b, s.whole.meaning.findProc? root = some a ∧ s.graph.findProc? root = some b ∧
      Interleavings s.whole.meaning s.graph a b := by
  obtain ⟨cert,a,b,_,left,right⟩ := workers s ran
  exact ⟨a,b,left,right,fun _ _ _ _ _ => Scheduling.stock_equivalent cert left right,
    fun driver _ _ _ _ _ _ _ => Scheduling.hosted_equivalent cert left right (Scheduling.Replies.byLeaf cert driver),
    fun _ _ _ _ _ => Scheduling.stock_diverges cert left right,
    fun driver _ _ _ _ _ _ _ => Scheduling.hosted_diverges cert left right (Scheduling.Replies.byLeaf cert driver)⟩

end ViveProofs.Scheduling
