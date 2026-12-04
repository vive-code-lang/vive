-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Session
import ViveProofs.Concurrency.Serial.Left

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Interference (Chain)

theorem idle : Script d p cfg policy (.returned stop hs bs) s bits ticks (.returned stop hs bs) s bits := by
  induction ticks with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

namespace Session
variable {e : Session σ} {view : Projection σ κ ρ} {op : Projection.Operation κ}

/-- Every actual live turn is represented and every represented
    turn is realized with the same timestamp and proposal. -/
structure Tracks (e : Session σ) (view : Projection σ κ ρ) (op : Projection.Operation κ) : Prop where
  advance : ∀ {t s i bits u z}, e.Seen t s → phase t = .live → e.step i s t bits = .ok (u,z) →
    view.transfer op i t s bits u z
  actual : ∀ {t s i bits v}, e.Seen t s → Projection.follows op i (view.data t s bits) v →
    ∃ u z, e.step i s t bits = .ok (u,z) ∧ view.data u z (bits.next (asked i t)) = v ∧ view.retained z.2 = view.retained s.2

theorem Tracks.of_progress (ready : e.ready e.start e.initial)
    (send : ∀ {t s i bits u z}, e.Seen t s → phase t = .live → e.step i s t bits = .ok (u,z) →
      view.transfer op i t s bits u z) : e.Tracks view op where
  advance := send
  actual := by
    intro t s i bits v seen_ go
    obtain ⟨_,_,act⟩ := (seen_.ready ready).now i bits
    have live : phase t = .live := (Interference.phase_job t).symm.trans (Move.live go)
    obtain ⟨run,kept⟩ := send seen_ live act
    exact ⟨_,_,act,Projection.follows.unique run go,kept⟩

variable (ok : e.Tracks view op)
include ok

/-- A scripted execution projects to any relation covering
    the selected transitions at reachable states. Only live
    turns count towards the path length. -/
theorem Tracks.walk {P : Nat → Prop} {R : Projection.Value κ → Projection.Value κ → Prop}
    (transfer : ∀ {i t s b v}, P i → e.Seen t s → Projection.follows op i (view.data t s b) v → R (view.data t s b) v)
    (path_ : e.follows t s bits ticks u z rest) (allowed : ∀ i ∈ ticks, P i) (located : e.Seen t s) :
    ∃ n ≤ ticks.length, (phase u = .live → n = ticks.length) ∧
      Chain R (view.data t s bits) n (view.data u z rest) ∧ view.retained z.2 = view.retained s.2 := by
  induction path_ with
  | nil => exact ⟨0,by simp,fun _ => rfl,.stop,rfl⟩
  | @cons tick first t b mid v ts last state rest step tail ih =>
    by_cases live : phase t = .live
    · obtain ⟨move,kept⟩ := ok.advance located live step
      obtain ⟨n,le,size,more,host⟩ := ih (fun i h => allowed i (List.mem_cons_of_mem _ h)) (located.after step)
      exact ⟨n+1,Nat.succ_le_succ le,fun h => congrArg Nat.succ (size h),
        .next (transfer (allowed tick List.mem_cons_self) located move) more,host.trans kept⟩
    · cases t <;> try contradiction
      cases Script.unique (Script.cons step tail) idle
      exact ⟨0,Nat.zero_le _,fun h => (live h).elim,.stop,rfl⟩

theorem Tracks.left (path_ : e.path bits (List.replicate n 0) t s r) :
    ∃ k ≤ n, Serial.Steps op (view.data e.start e.initial bits) k (view.data t s r) ∧ view.retained s.2 = view.retained e.host := by
  obtain ⟨k,le,_,ch,kept⟩ := ok.walk (P := (· = 0)) (R := Projection.follows op 0) (fun h _ step => by cases h; exact step)
    path_ (fun i h => (List.mem_replicate.mp h).2) e.initial_seen
  exact ⟨k,by simpa using le,ch,kept⟩

theorem Tracks.realize (start_ : e.Seen t s) (path_ : Chain (Projection.follows op 0) (view.data t s bits) n x) :
    ∃ u z rest, e.follows t s bits (List.replicate n 0) u z rest ∧ view.data u z rest = x ∧ view.retained z.2 = view.retained s.2 := by
  induction n generalizing t s bits with
  | zero => cases path_; exact ⟨_,_,_,.nil,rfl,rfl⟩
  | succ n ih =>
    cases path_ with
    | next first tail =>
      obtain ⟨u,v,act,rfl,kept⟩ := ok.actual start_ first
      obtain ⟨_,_,_,more,finish,preserved⟩ := ih (start_.after act) tail
      exact ⟨_,_,_,.cons act more,finish,preserved.trans kept⟩

end Session

end ViveProofs.Scheduling.Admission.Dynamic
