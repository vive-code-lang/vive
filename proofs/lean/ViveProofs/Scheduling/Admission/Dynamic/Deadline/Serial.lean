-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Measure

namespace ViveProofs.Scheduling.Admission.Dynamic.Deadline
open Vive.Core Reference

open Scheduler (Task World)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Dynamic.History (pack marker)
variable {e : Session σ} {s z : World × σ} {t u : Task} {bits : Bits}


/-- The first return when all visits use a specified selector. -/
def Cost (e : Session σ) (i : Nat) (t : Task) (s : World × σ) (bits : Bits) (n : Nat) :=
  ∀ k, count e t s bits (List.replicate k i) = if n ≤ k then some n else none

private theorem zero (done : phase t ≠ .live) : Cost e i t s bits 0 := by
  intro k
  rw [count.eq_def,if_neg done,if_pos (Nat.zero_le k)]

private theorem add (live : phase t = .live) (step_ : e.step i s t bits = .ok (u,z))
    (tail : Cost e i u z (bits.next (asked i t)) n) : Cost e i t s bits (n+1) := by
  intro k
  cases k
  · simp [count,live]
  rename_i k
  rw [List.replicate_succ,count.eq_def,if_pos live]
  simp only [step_]
  rw [tail k]
  by_cases h : n ≤ k <;> simp [h]

/-- A completed fixed-order probe consumes a definite grant
    prefix, and its first-return time is the same for every
    possible continuation of that prefix. -/
theorem cost (run : e.follows t s bits (List.replicate n i) u z r) (stopped : phase u ≠ .live) :
    ∃ pre k, bits = pack pre r ∧ ∀ tail, Cost e i t s (pack pre tail) k := by
  induction n generalizing t s bits with
  | zero => cases run; exact ⟨[],0,rfl,fun _ => zero stopped⟩
  | succ n ih =>
    by_cases done : phase t ≠ .live
    · cases t <;> try contradiction
      cases run.unique idle
      exact ⟨[],0,rfl,fun _ => zero done⟩
    have live := Classical.not_not.mp done
    cases run with
    | cons one next_ =>
      obtain ⟨pre,k,eq,known⟩ := ih next_
      cases flag : asked i t
      · simp only [Bits.next,flag,Bool.false_eq_true,↓reduceIte] at eq
        refine ⟨pre,k+1,eq,fun tail => add live ((unused flag _ bits).trans one) ?_⟩
        simpa [Bits.next,flag] using known tail
      · simp only [Bits.next,flag,↓reduceIte] at eq
        refine ⟨bits 0::pre,k+1,History.unfold_pack.mpr ⟨rfl,eq⟩,fun tail => ?_⟩
        apply add (bits := pack (bits 0::pre) tail) live one
        rw [flag]
        exact known tail

def Serial (e : Session σ) (pre : List Bool) (n : Nat) := ∀ tail, Cost e 0 e.start e.initial (pack pre tail) n

theorem Serial.returns (h : Serial e pre n) (r : Bits) : Returns e (pack pre r) (List.replicate k 0) ↔ n ≤ k := by
  rw [←reads,clock,h r k]
  split <;> simp_all

theorem serial (run : e.path (pack pre marker) (List.replicate n 0) t s marker) (stopped : phase t ≠ .live) :
    ∃ k, Serial e pre k := by
  obtain ⟨_,k,eq,all⟩ := cost run stopped
  rw [History.packed eq]
  exact ⟨k,all⟩

theorem serial_iff (known : ∃ n, Serial e pre n) :
    clock e (pack pre marker) (List.replicate ticks 0) = some n ↔ Serial e pre n ∧ n ≤ ticks := by
  constructor
  · intro found
    obtain ⟨j,limit⟩ := known
    rw [clock,limit marker ticks] at found
    split at found
    · cases found; exact ⟨limit,by assumption⟩
    · contradiction
  · rintro ⟨limit,le⟩
    rw [clock,limit marker ticks,if_pos le]

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
