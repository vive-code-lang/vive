-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Traversal.Stores.Segment
import Vive.Core.Reference.Interleaving.Execute

/-! # Byte traversal in a public scheduler run

    The caller can identify the activation by any path through its
    current joins. The remaining ticks include a segment up to and
    including the first exhausted guard. `Segment.writes` gives its
    ordered stores with the physical post-state byte, `Segment.visits`
    its logical index trace. -/
namespace ViveProofs.Traversal.Stores
open Vive.Core Reference Interleaving
open ViveProofs.Concurrency.Routing
open Scheduler (Task World)
open Vive.Runtime.Service (Grants RunOptions)

def boot (q : CheckedProc) (args : Slots) (m : Memory) :=
  Scheduler.boot q args (Grants.ofEntry q.decl.capabilities.entry.model) m 17

variable {scope : Hosted.Certificate src p name} {loop : Loop q head}

theorem execute (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (rights : Hosted.permissions p scope.frame.names) (initial : valid m v)
    (ok : Scheduler.execute p scope.proc args (Grants.ofEntry scope.proc.decl.capabilities.entry.model) cfg policy fuel m = .ok out)
    (schedule : List.range fuel = start ++ tail)
    (startRan : Schedule.run p cfg policy (boot scope.proc args m).1 (boot scope.proc args m).2 start = .ok (t,w))
    (placed : subtree path t = some (.active actor)) (point : Point loop v b n actor i last) :
    ∃ during later end_ after, tail = during ++ later ∧ Segment p cfg policy path loop v b n t w i during end_ after n true := by
  have good : Preserved p cfg policy v (boot scope.proc args m).1 (boot scope.proc args m).2 :=
    rooted (scope := scope) typed rights initial
  obtain ⟨result_,held,rows,world,run,_⟩ := Schedule.executed_iff.mp ok
  change Schedule.run p cfg policy (boot scope.proc args m).1 (boot scope.proc args m).2 (List.range fuel) = _ at run
  rw [schedule,Schedule.run_append,startRan] at run
  exact point.completed (good.after startRan) placed run

end ViveProofs.Traversal.Stores
