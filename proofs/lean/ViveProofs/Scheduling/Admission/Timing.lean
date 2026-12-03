-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Total

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical.Borrowed (aligned Actuals)
open Vive.Runtime.Service (RunOptions)
open ViveProofs.Concurrency

namespace Catalog
variable {c : Catalog src compiled root target nominal} {key : Option String}

theorem Time.unique (h : c.Time key cfg policy xs mem a) (j : c.Time key cfg policy xs mem b) : a = b := by
  have le (n : Nat) : a ≤ n ↔ b ≤ n := by
    simpa using (h (List.range n)).symm.trans (j (List.range n))
  exact Nat.le_antisymm ((le b).mpr (Nat.le_refl _)) ((le a).mp (Nat.le_refl _))

variable (c : Catalog src compiled root target nominal)

private def trial (key : Option String) (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) :=
  Lexical.entry (Mask.graph key.toList c.original.graph) (Mask.proc key.toList c.worker) cfg policy xs mem

private theorem trial_run (mem_ : key ∈ c.choices) :
    (c.trial key cfg policy xs mem).run ticks = c.frozen key cfg policy xs mem ticks := by
  unfold trial
  rw [←Instance.worker (c.instances key mem_)]
  exact Instance.prepared _

private def record (s : Interference.Source) := Confluence.observe s.graph s.cfg s.policy s.start s.world

private theorem record_eq (s : Interference.Source) : (record s ticks).result = s.run ticks := Confluence.recorded

private theorem exactTime (mem_ : key ∈ c.choices) (args : aligned c.worker xs) (ok : c.assumptions xs mem)
    (done : Stops (c.frozen key cfg policy xs mem ticks)) :
    c.Time key cfg policy xs mem ((record (c.trial key cfg policy xs mem) ticks).elapsed) := by
  let cert := c.instances key mem_
  have fits : aligned cert.proc xs := by simpa [Instance.worker cert] using args
  have conn : Interference.Connection (c.trial key cfg policy xs mem) := by
    unfold trial
    rw [←Instance.worker cert]
    exact cert.connection (cert.accepts fits (ok _ mem_))
  rw [←c.trial_run mem_] at done
  obtain ⟨_,_,_,_,first⟩ := done
  intro ys
  rw [←c.trial_run mem_]
  constructor
  · rintro ⟨_,_,_,_,ran⟩
    exact (conn.result first ran).1 rfl
  · intro enough
    obtain ⟨_,_,_,ran,_⟩ := conn.run first enough
    exact ⟨_,_,_,_,ran⟩

/-- Measure one case on one order of worker selections. -/
def clock (cfg : RunOptions) (policy : RunPolicy) (xs : Actuals) (mem : Memory) (ticks : List Nat) (key : Option String) :=
  let r := record (c.trial key cfg policy xs mem) ticks
  match r.result with
  | .ok (.returned ..,_) => some r.elapsed
  | _ => none

theorem clock_iff (mem_ : key ∈ c.choices) (args : aligned c.worker xs) (ok : c.assumptions xs mem) :
    c.clock cfg policy xs mem ticks key = some n ↔ c.Time key cfg policy xs mem n ∧ n ≤ ticks.length := by
  simp only [clock,record_eq,c.trial_run mem_]
  constructor
  · intro yes
    split at yes <;> try contradiction
    cases yes
    have done : Stops (c.frozen key cfg policy xs mem ticks) := ⟨_,_,_,_,by assumption⟩
    have t := c.exactTime mem_ args ok done
    exact ⟨t,(t ticks).mp done⟩
  · rintro ⟨time,len⟩
    have done := (time ticks).mpr len
    have t := c.exactTime mem_ args ok done
    obtain ⟨_,_,_,_,r⟩ := done
    rw [r,t.unique time]

end Catalog

end ViveProofs.Scheduling.Admission
