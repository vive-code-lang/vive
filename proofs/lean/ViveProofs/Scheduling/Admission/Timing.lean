-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Total

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency

variable {c : Translation src compiled root target nominal selection} {mask : Mask}

theorem Duration.unique (h : Duration c mask cfg policy xs mem a) (j : Duration c mask cfg policy xs mem b) : a = b := by
  have le (n : Nat) : a ≤ n ↔ b ≤ n := by
    simpa using (h (List.range n)).symm.trans (j (List.range n))
  exact Nat.le_antisymm ((le b).mpr (Nat.le_refl _)) ((le a).mp (Nat.le_refl _))

private def candidate (c : Translation src compiled root target nominal selection) (mask : Mask) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) :=
  Lexical.entry (Mask.graph mask c.graph) (Mask.proc mask c.lexical.entry.proc) cfg policy xs mem

private theorem trial_run (cert : Instance c keys mask) :
    (candidate c mask cfg policy xs mem).run ticks = trial c mask cfg policy xs mem ticks := by
  unfold candidate
  rw [←Instance.worker cert]
  exact Instance.prepared _

private def record (s : Interference.Source) := Confluence.observe s.graph s.cfg s.policy s.start s.world

private theorem record_eq (s : Interference.Source) : (record s ticks).result = s.run ticks := Confluence.recorded

private theorem exactTime (cert : Instance c keys mask) (args : aligned c.lexical.entry.proc xs) (ok : cert.assumptions xs mem)
    (done : Stops (trial c mask cfg policy xs mem ticks)) :
    Duration c mask cfg policy xs mem ((record (candidate c mask cfg policy xs mem) ticks).elapsed) := by
  have fits : aligned cert.proc xs := by simpa [Instance.worker cert] using args
  have conn : Interference.Connection (candidate c mask cfg policy xs mem) := by
    unfold candidate
    rw [←Instance.worker cert]
    exact cert.connection (cert.accepts fits ok)
  rw [←trial_run cert] at done
  obtain ⟨_,_,_,_,first⟩ := done
  intro ys
  rw [←trial_run cert]
  constructor
  · rintro ⟨_,_,_,_,ran⟩
    exact (conn.result first ran).1 rfl
  · intro enough
    obtain ⟨_,_,_,ran,_⟩ := conn.run first enough
    exact ⟨_,_,_,_,ran⟩

/-- Measure one case on one order of worker selections. -/
def measure (c : Translation src compiled root target nominal selection) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (ticks : List Nat) (mask : Mask) :=
  let r := record (candidate c mask cfg policy xs mem) ticks
  match r.result with
  | .ok (.returned ..,_) => some r.elapsed
  | _ => none

theorem Instance.measure_iff (cert : Instance c keys mask) (args : aligned c.lexical.entry.proc xs) (ok : cert.assumptions xs mem) :
    measure c cfg policy xs mem ticks mask = some n ↔ Duration c mask cfg policy xs mem n ∧ n ≤ ticks.length := by
  simp only [measure,record_eq,trial_run cert]
  constructor
  · intro yes
    split at yes <;> try contradiction
    cases yes
    have done : Stops (trial c mask cfg policy xs mem ticks) := ⟨_,_,_,_,by assumption⟩
    have t := exactTime cert args ok done
    exact ⟨t,(t ticks).mp done⟩
  · rintro ⟨time,len⟩
    have done := (time ticks).mpr len
    have t := exactTime cert args ok done
    obtain ⟨_,_,_,_,r⟩ := done
    rw [r,t.unique time]

namespace Catalog
variable {c : Catalog src compiled root target nominal}

theorem Time.unique (h : c.Time key cfg policy xs mem a) (j : c.Time key cfg policy xs mem b) : a = b :=
  Duration.unique h j

variable (c : Catalog src compiled root target nominal)

def clock (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (ticks : List Nat) (key : Option String) :=
  measure c.original cfg policy xs mem ticks key.toList

theorem clock_iff (mem_ : key ∈ c.choices) (args : aligned c.worker xs) (ok : c.assumptions xs mem) :
    c.clock cfg policy xs mem ticks key = some n ↔ c.Time key cfg policy xs mem n ∧ n ≤ ticks.length :=
  (c.instances key mem_).measure_iff args (ok key mem_)

end Catalog

end ViveProofs.Scheduling.Admission
