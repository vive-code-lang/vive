-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Replay
import ViveProofs.Concurrency.Interference.Sites

/-! Reflect the left-priority path into the actual scheduler. Only
    projection and progress are needed to realize this order. The
    confluence proof separately permits every other ordering. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Interleaving
open Vive.Compiler.Correspondence
open Interference (Source state)
open Confluence (job)

structure Model (c : Interference.Source) : Prop where
  ready : Runnable.Throughout c.graph c.cfg c.policy Hosted.closed c.start c.world () (fun _ _ => true)
  valid : ∀ {ts t w}, c.run ts = .ok (t,w) → Interference.Clean (job t) ∧ ∀ a ∈ Interference.leaves (job t), Interference.supports a

theorem model (conn : Interference.Connection c) : Model c := by
  refine ⟨conn.ready,fun {ts t w} ran => ?_⟩
  have x := conn.valid (x := state t w) ⟨t,w,ts,ran,rfl⟩
  exact ⟨x.clean,x.allowed⟩

theorem admitted {scope : Hosted.Certificate src p name} (profile : Interference.inventory p Interference.allowed)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ready : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true)) :
    Model (Interference.Source.entry p cfg policy scope.proc args m) := by
  refine ⟨ready,fun ran => ?_⟩
  obtain ⟨clean,active⟩ := Interference.known (Interference.visits (scope := scope) typed ran)
  exact ⟨clean,fun a h => (active a h).accepts profile⟩

private theorem Model.reflect (conn : Model c) (xs : ordered c.graph c.cfg c.policy start k last)
    (now : start = state t w) (before : c.run ts = .ok (t,w))
    (actual : Schedule.run c.graph c.cfg c.policy t w (List.replicate k 0) = .ok (u,z)) : state u z = last := by
  induction xs generalizing t w ts with
  | stop => cases actual; exact now.symm
  | next one _ ih =>
    cases now
    rw [List.replicate_succ] at actual
    obtain ⟨⟨child,v⟩,move,more⟩ := Result.bind_ok actual
    have prior : c.run (ts++[0]) = .ok (child,v) := by
      unfold Interference.Source.run at before ⊢
      rw [Schedule.run_append,before]
      change Schedule.run _ _ _ t w [0] = _
      rw [Schedule.run,move]
      rfl
    obtain ⟨clean,allowed⟩ := conn.valid before
    have live : Scheduling.phase t = .live := (Interference.phase_job t).symm.trans one.live
    obtain ⟨same,mem⟩ := one.unique (Interference.project live clean allowed move)
    exact ih (Prod.ext same mem) prior more

theorem Model.follows (conn : Model c)
    (xs : ordered c.graph c.cfg c.policy (state c.start c.world) k (stop ok slots final)) :
    ∃ hs bs z, c.run (List.replicate k 0) = .ok (.returned (.returned ok slots) hs bs,z) ∧ z.memory = final := by
  obtain ⟨_,_,actual⟩ := conn.ready.stock (List.replicate k 0)
  have target := conn.reflect xs rfl (ts := []) rfl actual
  obtain ⟨_,_,rfl⟩ := job.done (congrArg Prod.fst target)
  exact ⟨_,_,_,actual,congrArg Prod.snd target⟩

theorem left {p : Checked} (ok : replayable p) (resolved : p.findProc? name = some q)
    (conn : Model (Interference.Source.entry p cfg policy q args m))
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (out,endMem)) :
    ∃ k ≤ fuel, ∃ hs bs w, (Interference.Source.entry p cfg policy q args m).run (List.replicate k 0) =
      .ok (.returned out hs bs,w) ∧ w.memory = endMem := by
  have before : Known p (Machine.frame q args) [] := Known.entry (name := name) (by simp only [Machine.findProc,resolved])
  obtain ⟨_,_,rfl⟩ := returns ok before ran
  obtain ⟨k,le,route⟩ := replay (cfg := cfg) ok before ran
  exact ⟨k,le,conn.follows route⟩

theorem scheduled (ok : replayable p) (resolved : p.findProc? name = some q)
    (conn : Interference.Connection (Interference.Source.entry p cfg policy q args m))
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (out,endMem)) :
    ∃ hs bs w, (Interference.Source.entry p cfg policy q args m).run (List.range fuel) =
      .ok (.returned out hs bs,w) ∧ w.memory = endMem := by
  obtain ⟨k,le,_,_,_,first,rfl⟩ := left ok resolved (model conn) ran
  apply conn.run first
  have duration := (conn.result first first).1 rfl
  simp only [List.length_replicate] at duration
  simpa using Nat.le_trans duration le

end ViveProofs.Concurrency.Serial
