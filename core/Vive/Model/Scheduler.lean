import Vive.Model.Scheduler.Check
import Vive.StandardHistory
import Vive.Model.Scheduler.Grants

namespace Vive.Model.Scheduler

open Vive.Runtime.Service (Grants granted)
open Language
open Standard (Ctx Op Cut Local Shared Event)

def Executable.initial {p : Checked} (e : Executable p) (id : Nat) :=
  e.grants.initial id

def Executable.shared {p : Checked} (e : Executable p) := e.grants.shared

/-- A program that received no publication or transaction cannot change the
corresponding store, even while other children are running or waiting. -/
structure Untouched (a : Grants) (before after : Shared 3) : Prop where
  publication : a.publication = false → before.2.1 = after.2.1
  transaction : a.transaction = false → before.2.2 = after.2.2

private theorem untouched_step {a : Grants} {id : Nat}
    (step : (Standard.model 1 Standard.ticket id).acts a.territory g h) : Untouched a g h := by
  constructor
  · intro absent
    have act := step.2.1
    change (Frame.model (AtomicLibrary.model Standard.ticket)).acts
      (granted a.publication ()) g.2.1 h.2.1 at act
    rw [absent] at act
    exact act
  · intro absent
    have act := step.2.2
    change (Frame.model (ProtocolLibrary.model id)).acts
      (granted a.transaction true) g.2.2 h.2.2 at act
    rw [absent] at act
    exact act

private theorem untouched_run {p : Checked} {a : Grants} {id : Nat}
    (typed : Typed Standard.rules (Standard.model 1 Standard.ticket id) p.core a.territory g outs s)
    (world : (Standard.model 1 Standard.ticket id).world g)
    (ran : run (Standard.runtime 1 Standard.ticket) (erase p.core) s g turns = some (t,h)) :
    Untouched a g h := by
  refine Language.run_preserves (Standard.laws 1 Standard.ticket id) p.admitted typed world ran
    (P := Untouched a g) ⟨fun _ => rfl, fun _ => rfl⟩ ?_
  intro _ _ prior act
  have next := untouched_step act
  exact ⟨fun m => (prior.publication m).trans (next.publication m),
    fun m => (prior.transaction m).trans (next.transaction m)⟩

/-- The entry certificate supplies the initial tree and world invariants
    used by library-specific proofs of the checked schedule. -/
theorem Executable.initial_typed {p : Checked} (e : Executable p) (id : Nat) :
    let model := Standard.model 1 Standard.ticket id
    Typed Standard.rules model p.core e.grants.territory e.shared e.decl.exits
      (.active e.mainId 0 (e.initial id)) ∧ model.world e.shared := by
  exact ⟨Typed.enter (Standard.laws 1 Standard.ticket id) p.admitted e.lookup
    (e.fresh ▸ initialized e.grants id), validWorld e.grants id⟩

theorem absent_unchanged {p : Checked} (e : Executable p) (id : Nat)
    (ran : run (Standard.runtime 1 Standard.ticket) p.image
      (.active e.mainId 0 (e.initial id)) e.shared turns = some (s,g)) : Untouched e.grants e.shared g := by
  obtain ⟨typed,world⟩ := e.initial_typed id
  exact untouched_run typed world ran

/-- The actual image resolved by the frontend is safe on every finite schedule.
Synchronous heap unwind at any prefix releases each observed allocation once,
including allocations held by suspended callers and forked children. External
transactions settle according to their protocol on a program return. -/
theorem executable_safe {p : Checked} (e : Executable p) (id : Nat)
    (turns : List (Turn Event)) :
    let start : Machine Local Cut := .active e.mainId 0 (e.initial id)
    let issued := StandardHistory.history 1 Standard.ticket p.image start e.shared turns
    let model := Standard.model 1 Standard.ticket id
    ∃ s g, run (Standard.runtime 1 Standard.ticket) p.image start e.shared turns = some (s,g) ∧
      model.world g ∧ StandardHistory.HeapPrefix s issued ∧ StandardHistory.HeapUnwind s issued ∧
      ∀ b x, s.result? = some (b,x) →
        model.rep e.grants.territory (pick e.decl.exits b) x g ∧ Returned e.grants id issued x g := by
  obtain ⟨s,g,ran,typed,good,fin⟩ := checked_run (Standard.laws 1 Standard.ticket id)
    p.admitted e.lookup (e.fresh ▸ initialized e.grants id) (validWorld e.grants id) turns
  have actual := StandardHistory.run_births ran
  simp only [StandardHistory.rows, StandardHistory.heapTree, System.allRows, Grants.initial,
    System.initial_born, List.nil_append] at actual
  have hp := StandardHistory.HeapPrefix.of_typed typed actual
  refine ⟨s, g, ran, good, hp, hp.unwind, ?_⟩
  intro b x out
  have rep := fin b x out
  exact ⟨rep, returned rep good (e.terminal b) (StandardHistory.result_rows out ▸ actual)⟩

end Vive.Model.Scheduler
