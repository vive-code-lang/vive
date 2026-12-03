-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Inventory.Collected
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Resident

/-! Postcondition of a completed hosted task dispatcher, for
    every actual order of worker visits and fork decisions.
    Queue, token and memory share the source journal. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.Hosted (Driver)
open Dialogue (Env Method)
open Dialogue.Scheduled (Route Needs Summary return_ prior call)
open Vive.Memory (Interleave)
open Workers (Bindings First actual half)
variable {l : Workers.Linked prog p q} {u : Scope} {d : Driver σ}

open Inventory (Scene Collected Timeline Fresh Localized payload)
variable {f : Method p dst} {r : Claim.Request}

structure Settlement (f : Method p dst) (u : Scope) (r : Claim.Request) (initial : Bool)
    (log : List Mark) (m : Memory) (host : Store) (last : Scene) extends Collected f r initial last, Localized r m where
  settled : m.arenas[r.pool]? = some last.cells
  retired : u.ready id (payload r last) last.flag host
  journal : Timeline f u r (Inventory.initial r initial) false log last false

theorem TeamLog.settled (fresh : Fresh r) (ready : u.ready id r.original flag before)
    (source : TeamLog f u.id r.policy r.pool count xs) (real_ : Effects r.memory before xs m after) :
    ∃ t, Settlement f u r flag xs m after t := by
  obtain ⟨workers,positive,_,credits⟩ := source.transfers
  obtain ⟨t,state,log⟩ := Inventory.follow credits (Inventory.entered fresh ready) real_
  rw [Inventory.permit_resting] at log
  exact ⟨t,state.toSound.collected positive,state.toLocalized,state.cells,Inventory.ready (load := id) state,log⟩

/-- This rule composes with a caller supplying just the effects
    observed during the actual invocation of the dispatcher. -/
theorem Team.evaluated (team : Team l) (supply : Supplies l u.id d) (self_ : Machine.findProc p q.decl.name = .ok q)
    (fresh : Fresh r) (ready : u.ready id r.original flag before)
    (source : run d p r.policy q (actual u r.pool count) xs tag slots)
    (real_ : Effects r.memory before xs m after) :
    tag = true ∧ Prefix (actual u r.pool count) slots ∧ ∃ t, Settlement l.lane.method u r flag xs m after t := by
  obtain ⟨ok,ret,log⟩ := team.visited supply self_ count _ _ _ source
  exact ⟨ok,ret,log.settled fresh ready real_⟩

theorem Team.settles (team : Team l) (supply : Publication p d) (valid : l.valid r) (provided : ProviderEffects d load)
    (self_ : Machine.findProc p q.decl.name = .ok q) (fresh : Fresh r) (ready : u.ready load r.original flag before)
    {a : Scheduler.Activation} {w : Scheduler.World} (outer : a.stack = [])
    (initial_ : a.frame = Machine.frame q (actual u r.pool count)) (memory : w.memory = r.memory)
    (run_ : Interleaving.Hosted.run d p cfg r.policy (.active a) (w,before) fuel admit =
      .ok (.returned (.returned tag slots) grants banks,v,after)) :
    tag = true ∧ Prefix (actual u r.pool count) slots ∧ ∃ xs t, TeamLog l.lane.method u.id r.policy r.pool count xs ∧
      Interleaving.CallTree.Record observe d p cfg r.policy admit (.active a) w before fuel (.returned (.returned tag slots) grants banks) v after xs ∧
      Settlement l.lane.method u r flag xs v.memory (load after) t := by
  obtain ⟨xs,record_,tree,flow⟩ := (Interleaving.CallTree.executed outer observe).mp run_
  rw [memory] at flow
  rw [initial_] at tree
  have old := resident_ ready (f := l.lane.method) ⟨r,rfl,valid⟩
  have sequence := effects provided flow
  obtain ⟨ok,ret,log⟩ := team.checked supply self_ old tree sequence
  obtain ⟨t,done_⟩ := log.settled fresh ready sequence
  exact ⟨ok,ret,xs,t,log,record_,done_⟩

theorem Settlement.after_signal (done_ : Settlement f u r flag (xs ++ .atomic (.set key_) :: ys) m h t) :
    t.flag = true ∧ (Inventory.claims ys).length ≤ 1 := done_.journal.after_signal

theorem Settlement.order (done_ : Settlement f u r flag log m h t) :
    Inventory.claims log ++ (List.range t.jobs.size).reverse = (List.range r.jobs.size).reverse :=
  done_.journal.claims

end Vive.Core.Reference.Library.TaskGroup.Scheduled
