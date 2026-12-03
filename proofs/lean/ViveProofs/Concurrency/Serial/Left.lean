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
  project : ∀ {ts t w u z}, c.run ts = .ok (t,w) → Scheduling.phase t = .live →
    Scheduler.step c.graph c.cfg c.policy 0 w t = .ok (u,z) →
    pulse (Interference.advance c.graph c.cfg c.policy) (state t w) (state u z)

theorem model (conn : Interference.Connection c) : Model c := by
  refine ⟨conn.ready,fun {ts t w _ _} ran live move => ?_⟩
  have x := conn.valid (x := state t w) ⟨t,w,ts,ran,rfl⟩
  exact Interference.project live x.clean x.allowed move

theorem admitted {scope : Hosted.Certificate src p name} (profile : Interference.inventory p Interference.allowed)
    (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
    (ready : Runnable.Progress p cfg policy scope.proc args m Hosted.closed () (fun _ _ => true)) :
    Model (Interference.Source.entry p cfg policy scope.proc args m) := by
  refine ⟨ready,fun ran live move => ?_⟩
  obtain ⟨clean,active⟩ := Interference.known (Interference.visits (scope := scope) typed ran)
  exact Interference.project live clean (fun a h => (active a h).accepts profile) move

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
    have live : Scheduling.phase t = .live := (Interference.phase_job t).symm.trans one.live
    obtain ⟨same,mem⟩ := one.unique (conn.project before live move)
    exact ih (Prod.ext same mem) prior more

theorem Model.follows (conn : Model c)
    (xs : ordered c.graph c.cfg c.policy (state c.start c.world) k (final s endMem)) :
    ∃ hs bs z, c.run (List.replicate k 0) = .ok (.returned s hs bs,z) ∧ z.memory = endMem := by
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
  obtain ⟨k,le,route⟩ := replay (cfg := cfg) ok before ran
  exact ⟨k,le,conn.follows route⟩

/-- A serial projection together with a sufficient budget for
    realizing the same terminal observation in each worker order. -/
structure Linear (c : Source) : Prop extends Model c where
  length : ∀ {xs out hs bs w}, c.run xs = .ok (.returned out hs bs,w) → c.time xs ≤ xs.length
  reorder : ∀ {xs ys out hs bs w}, c.run xs = .ok (.returned out hs bs,w) → c.time xs ≤ ys.length →
    ∃ h b z, c.run ys = .ok (.returned out h b,z) ∧ z.memory = w.memory

theorem linear (conn : Interference.Connection c) : Linear c :=
  ⟨model conn,fun h => (conn.result h h).1 rfl,fun h len => conn.run h len⟩

theorem Linear.scheduled (ok : replayable p) (resolved : p.findProc? name = some q)
    (conn : Linear (Interference.Source.entry p cfg policy q args m))
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (out,endMem)) :
    ∃ hs bs w, (Interference.Source.entry p cfg policy q args m).run (List.range fuel) =
      .ok (.returned out hs bs,w) ∧ w.memory = endMem := by
  obtain ⟨k,le,_,_,_,first,rfl⟩ := left ok resolved conn.toModel ran
  apply conn.reorder first
  have duration := conn.length first
  simp only [List.length_replicate] at duration
  simpa using Nat.le_trans duration le

theorem scheduled (ok : replayable p) (resolved : p.findProc? name = some q)
    (conn : Interference.Connection (Interference.Source.entry p cfg policy q args m))
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (out,endMem)) :
    ∃ hs bs w, (Interference.Source.entry p cfg policy q args m).run (List.range fuel) =
      .ok (.returned out hs bs,w) ∧ w.memory = endMem :=
  (linear conn).scheduled ok resolved ran

end ViveProofs.Concurrency.Serial
