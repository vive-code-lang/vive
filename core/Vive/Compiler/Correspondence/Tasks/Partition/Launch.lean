-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Gate

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

open Interleaving (plainCut)
open Scheduler (Activation World Task)

def Gate.inputs (g : Gate p q dir n) (arm : Parallel.Arm) (parent : ByteView) (pivot : Nat) (rest : Slots) :=
  Interleaving.gather (entrySlots g.dispatch.proc (sent dir parent pivot rest)) arm

abbrev Gate.nextArgs (g : Gate p q dir n) := g.inputs g.site.left
abbrev Gate.childArgs (g : Gate p q dir n) := g.inputs g.site.right

theorem fetched {slots : Slots} {arm : Parallel.Arm} {j : Nat} (hit : arm.slots[j]? = some i) :
    (Interleaving.gather slots arm)[j]? = some slots[i]! := by
  simp [Interleaving.gather,hit]

theorem Gate.nextWindow {j : Nat} (g : Gate p q dir n) (hit : g.site.left.slots[j]? = some 0) :
    (g.nextArgs parent pivot rest)[j]? = some (view (left dir parent pivot)) := by
  unfold nextArgs inputs
  rw [fetched hit]
  simp [entrySlots,sent,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append]

theorem Gate.childWindow {j : Nat} (g : Gate p q dir n) (hit : g.site.right.slots[j]? = some 1) :
    (g.childArgs parent pivot rest)[j]? = some (view (right dir parent pivot)) := by
  unfold childArgs inputs
  rw [fetched hit]
  simp [entrySlots,sent,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append]

/-- Five visits perform the length check and window call and launch
    the left continuation and the right child. Neither worker has
    stepped yet. Each receives the dispatcher’s exact arguments. -/
theorem Gate.launched (g : Gate p q dir rest.size) (bounds : parent.length < UInt64.size)
    (fits : pivot ≤ parent.length) (allowed : policy.admitParallel) :
    let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
    ∃ parked lb rb w,
      Interleaving.Schedule.run p cfg policy (.active a) world [i,j,m,n,k] =
        .ok (.joining parked g.site plainCut
          (.active (original g.next.proc (g.nextArgs parent pivot rest) [] lb []))
          (.active (original g.child.proc (g.childArgs parent pivot rest) [] rb [])),w) ∧
          w.memory = world.memory := by
  obtain ⟨d,v,_,enter,mem,frame,grants,_⟩ := g.enter (stack := stack) (banks := banks) (saved := saved)
    (cfg := cfg) (policy := policy) (world := world) (i := i) (j := j) (m := m) (n := n) bounds fits
  obtain ⟨lb,rb,w,launch,store⟩ := Interleaving.launchAt (a := d) (w := v) (tick := k)
    (policy := policy) (cfg := cfg) (fork := g.site) (by rw [frame]; exact g.found)
    g.next.found g.child.found (by rw [frame]; exact g.split) grants (by simp [Interleaving.launches,allowed])
  dsimp only
  rw [show [i,j,m,n,k] = [i,j,m,n] ++ [k] from rfl,Interleaving.Schedule.run_append,enter]
  simp only [bind,Except.bind,Interleaving.Schedule.run,launch,frame]
  exact ⟨_,lb,rb,w,rfl,store.trans mem⟩

/-- Refusing dispatch selects the unstarted edge instead of creating
    child tasks. Both parent descriptors remain in the saved caller. -/
theorem Gate.denied (g : Gate p q dir rest.size) (bounds : parent.length < UInt64.size)
    (fits : pivot ≤ parent.length) (denied : policy.admitParallel = false) :
    let a := original q (supplied parent pivot.toUInt64 rest) stack banks saved
    ∃ d w back, Interleaving.Schedule.run p cfg policy (.active a) world [i,j,m,n,k] = .ok (.active d,w) ∧
      d.frame = {Machine.frame g.dispatch.proc (sent dir parent pivot rest) with pc := g.site.unstarted} ∧
      d.stack = back :: stack ∧ back.parents = [(1,parent),(0,parent)] ∧ w.memory = world.memory := by
  obtain ⟨d,v,b,enter,mem,frame,_,saved_,parents⟩ := g.enter (stack := stack) (banks := banks) (saved := saved)
    (cfg := cfg) (policy := policy) (world := world) (i := i) (j := j) (m := m) (n := n) bounds fits
  have at_ := Interleaving.hit (ParallelReturn.site_calls _ _ _ g.found).2.1
  have launch : Scheduler.step p cfg policy k v (.active d) =
      .ok (.active {d with frame := {d.frame with pc := g.site.unstarted}},v) := by
    simp [Scheduler.step,Scheduler.visit,Scheduler.active,frame,Machine.frame,at_,denied,g.fallible]
    rfl
  dsimp only
  rw [show [i,j,m,n,k] = [i,j,m,n] ++ [k] from rfl,Interleaving.Schedule.run_append,enter]
  simp only [bind,Except.bind,Interleaving.Schedule.run,launch]
  exact ⟨_,_,b,rfl,by simp [frame],saved_,parents,mem⟩

end Vive.Compiler.Correspondence.Tasks.Partition
