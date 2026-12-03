-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Left
import ViveProofs.Concurrency.Serial.Return
import ViveProofs.Concurrency.Interference

/-! # Serial and scheduled termination

    For certified independent workers, a serial return and a scheduled
    return are equivalent, with the same tag, returned slots and full
    memory. Each fork consumes a launch and a collection, and requires
    a return along each of its two arms. Serial execution replaces the
    collection by two calls. This gives a sharp fuel bound in terms of
    the number of scheduled turns. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Interleaving
open Interference (state)
open Vive.Compiler.Correspondence

private theorem Model.path (env : Model c) (prior : c.run before = .ok (t,w))
    (ran : Schedule.run c.graph c.cfg c.policy t w (List.replicate n 0) = .ok (u,z)) :
    ∃ k ≤ n, ordered c.graph c.cfg c.policy (state t w) k (state u z) := by
  induction n generalizing t w before with
  | zero => cases ran; exact ⟨0,Nat.le_refl _,.stop⟩
  | succ n ih =>
    by_cases live : Scheduling.phase t = .live
    · rw [List.replicate_succ] at ran
      obtain ⟨⟨next,v⟩,move,rest⟩ := Result.bind_ok ran
      have now : c.run (before++[0]) = .ok (next,v) := by
        unfold Interference.Source.run at prior ⊢
        rw [Schedule.run_append,prior]
        change Schedule.run _ _ _ t w [0] = _
        rw [Schedule.run,move]
        rfl
      obtain ⟨k,le,tail⟩ := ih now rest
      have one : pulse (Interference.advance c.graph c.cfg c.policy) (state t w) (state next v) :=
        env.project prior live move
      exact ⟨k+1,Nat.succ_le_succ le,.next one tail⟩
    · cases t <;> try contradiction
      rw [Schedule.idle] at ran
      cases ran
      exact ⟨0,Nat.zero_le _,.stop⟩

/-- Conversely, a left-priority return can run in the serial machine.
    This result only uses projection and progress. -/
theorem serial {p : Checked} (ok : replayable p) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (resolved : p.findProc? name = some q) (model : Model (Interference.Source.entry p cfg policy q args m))
    (first : (Interference.Source.entry p cfg policy q args m).run (List.replicate n 0) = .ok (.returned out hs bs,w)) :
    ∃ k, 4*k+1 ≤ 5*n ∧ Machine.exec p policy k (Machine.frame q args) [] m = .ok (out,w.memory) := by
  have before : Known p (Machine.frame q args) [] := Known.entry (name := name) (by simp only [Machine.findProc,resolved])
  obtain ⟨j,le,path⟩ := model.path (before := []) rfl first
  obtain ⟨k,size,done⟩ := reconstruct (cfg := cfg) (policy := policy) (result_ := out) (m := m) (count := j)
    (z := w.memory) ok closed before path
  exact ⟨k,by omega,done⟩

theorem Linear.serialize {p : Checked} (ok : replayable p) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (resolved : p.findProc? name = some q) (conn : Linear (Interference.Source.entry p cfg policy q args m))
    (first : (Interference.Source.entry p cfg policy q args m).run xs = .ok (.returned out hs bs,w)) :
    let duration := (Interference.Source.entry p cfg policy q args m).time xs
    ∃ k, 4*k+1 ≤ 5*duration ∧ Machine.exec p policy k (Machine.frame q args) [] m = .ok (out,w.memory) := by
  let n := (Interference.Source.entry p cfg policy q args m).time xs
  obtain ⟨_,_,_,run,same⟩ := conn.reorder first (ys := List.replicate n 0) (by simp only [List.length_replicate]; exact Nat.le_refl _)
  obtain ⟨k,le,done⟩ := serial ok closed resolved conn.toModel run
  exact ⟨k,le,by rwa [same] at done⟩

theorem serialize {p : Checked} (ok : replayable p) (closed : p.procs.all (·.decl.nativeLeaf.isNone))
    (resolved : p.findProc? name = some q) (conn : Interference.Connection (Interference.Source.entry p cfg policy q args m))
    (first : (Interference.Source.entry p cfg policy q args m).run xs = .ok (.returned out hs bs,w)) :
    let duration := (Interference.Source.entry p cfg policy q args m).time xs
    ∃ k, 4*k+1 ≤ 5*duration ∧ Machine.exec p policy k (Machine.frame q args) [] m = .ok (out,w.memory) :=
  (linear conn).serialize ok closed resolved first

/-- The set of terminal observations is identical. Nontermination in
    the serial machine is therefore equivalent to the absence of a
    terminal state under every scheduler order. -/
theorem equivalent (check : Interference.Certificate src p name) (argsOk : check.input args m) (ok : replayable p) :
    let q := check.scope.proc
    let e := Interference.Source.entry p cfg policy q args m
    (∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (result_,endMem)) ↔
      ∃ ticks hs bs w, e.run ticks = .ok (.returned result_ hs bs,w) ∧ w.memory = endMem := by
  have c := check.connection (cfg := cfg) (policy := policy) argsOk
  constructor
  · rintro ⟨fuel,done⟩
    exact ⟨List.range fuel,scheduled ok check.scope.resolved c done⟩
  · rintro ⟨_,_,_,_,run,rfl⟩
    obtain ⟨k,_,ran⟩ := serialize ok check.closed check.scope.resolved c run
    exact ⟨k,ran⟩

end ViveProofs.Concurrency.Serial
