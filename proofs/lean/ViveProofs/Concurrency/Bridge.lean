-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Bridge
import Vive.Core.Reference.Interleaving.Execute
import ViveProofs.Concurrency.Serial
import ViveProofs.Concurrency.Serial.Allocation.Schedule

/-! # Agreement of the two executable Reference engines

    The optimizer can remove the last dependency requiring the
    scheduled engine. Its replacement graph can still contain a
    fork. The reader proves both directions of finite execution
    on that graph with identical stops and memories. -/
namespace Vive.Core.Reference.Interleaving.Bridge
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Interference (Source)
open ViveProofs.Concurrency.Serial (Linear)

variable {p : Checked} {q : CheckedProc} {cfg : RunOptions} {policy : RunPolicy}

private theorem linear (c : Certificate p name) (options : c.arbitrary = true ∨ cfg = {})
    (typed : FrameOccupancy.Composition.Inputs p.records c.arms.scope.proc.decl args) :
    Linear (Source.entry p cfg policy c.arms.scope.proc args m) := by
  have conn := Interference.Full.Certificate.connect (cfg := cfg) (policy := policy) (m := m) c.arms typed
  rcases options with arbitrary | rfl
  · refine ⟨⟨conn.ready,?_⟩,fun h => (conn.result h h).1 rfl,fun h len => ⟨_,_,_,conn.run h len,rfl⟩⟩
    intro ticks t w u z prior live move
    have run := Hosted.ordinarySchedule (driver := Hosted.closed) (host := ()) prior
    obtain ⟨answers,_⟩ := Runnable.localProviders (driver := Hosted.closed) (names := c.arms.scope.frame.names) c.arms.closed
    rcases (c.arms.scope.prefixes typed answers run).outcome with ⟨forest,_⟩ | ⟨_,_,_,_,end_⟩
    · obtain ⟨clean,known⟩ := Interference.known (forest.visits c.arms.scope.control)
      exact Interference.project live clean (fun a mem => (known a mem).accepts arbitrary) move
    · cases end_
      contradiction
  · exact ViveProofs.Concurrency.Serial.Allocation.Profile.linear c.allocations c.arms.scope.resolved typed.arity conn

def observed (p : Checked) (q : CheckedProc) (cfg : RunOptions) (policy : RunPolicy) (args : Slots) (m : Memory) (fuel : Nat) :=
  (Scheduler.execute p q args (Runnable.grants q) cfg policy fuel m).map fun out => (out.stop,out.memory)

private theorem observed_iff : observed p q cfg policy args m fuel = .ok (stop,z) ↔
    ∃ held banks w, (Source.entry p cfg policy q args m).run (List.range fuel) = .ok (.returned stop held banks,w) ∧ w.memory = z := by
  unfold observed
  constructor
  · intro done
    cases eq : Scheduler.execute p q args (Runnable.grants q) cfg policy fuel m <;> simp only [eq,Except.map] at done
    · contradiction
    obtain ⟨_,_,_,_,ran,rfl⟩ := Schedule.executed_iff.mp eq
    cases done
    exact ⟨_,_,_,ran,rfl⟩
  · rintro ⟨held,banks,w,ran,rfl⟩
    have call : Scheduler.execute p q args (Runnable.grants q) cfg policy fuel m = .ok (Scheduler.report stop held banks w) :=
      Schedule.executed_iff.mpr ⟨_,_,_,_,ran,rfl⟩
    rw [call]
    rfl

theorem Certificate.forward (c : Certificate p name) (options : c.arbitrary = true ∨ cfg = {})
    (found : p.findProc? name = some q) (typed : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,z)) :
    observed p q cfg policy args m fuel = .ok (stop,z) := by
  cases Option.some.inj (found.symm.trans c.arms.scope.resolved)
  exact observed_iff.mpr (ViveProofs.Concurrency.Serial.Linear.scheduled c.sites found (linear c options typed) ran)

theorem Certificate.reverse (c : Certificate p name) (options : c.arbitrary = true ∨ cfg = {})
    (found : p.findProc? name = some q) (typed : FrameOccupancy.Composition.Inputs p.records q.decl args)
    (ran : observed p q cfg policy args m fuel = .ok (stop,z)) :
    ∃ k, 4*k+1 ≤ 5*fuel ∧ Machine.exec p policy k (Machine.frame q args) [] m = .ok (stop,z) := by
  cases Option.some.inj (found.symm.trans c.arms.scope.resolved)
  obtain ⟨_,_,_,scheduled,rfl⟩ := observed_iff.mp ran
  have conn := linear (m := m) (policy := policy) c options typed
  obtain ⟨k,le,done⟩ := ViveProofs.Concurrency.Serial.Linear.serialize c.sites c.arms.closed found conn scheduled
  have bound := conn.length scheduled
  simp only [List.length_range] at bound
  exact ⟨k,by omega,done⟩

theorem Certificate.runWith (c : Certificate p name) (options : c.arbitrary = true ∨ cfg = {})
    (found : p.findProc? name = some q) (typed : FrameOccupancy.Composition.Inputs p.records q.decl args) :
    (∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,z)) ↔
      ∃ fuel, (Scheduler.execute p q args (Runnable.grants q) cfg policy fuel m).map (fun out => (out.stop,out.memory)) = .ok (stop,z) := by
  constructor
  · rintro ⟨k,ran⟩
    exact ⟨k,c.forward options found typed ran⟩
  · rintro ⟨k,ran⟩
    obtain ⟨n,_,done⟩ := c.reverse options found typed ran
    exact ⟨n,done⟩

theorem Certificate.run (c : Certificate p name) (found : p.findProc? name = some q) (typed : FrameOccupancy.Composition.Inputs p.records q.decl args) :
    (∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,z)) ↔
      ∃ fuel, (Scheduler.execute p q args (Runnable.grants q) {} policy fuel m).map (fun out => (out.stop,out.memory)) = .ok (stop,z) :=
  c.runWith (.inr rfl) found typed

end Vive.Core.Reference.Interleaving.Bridge
