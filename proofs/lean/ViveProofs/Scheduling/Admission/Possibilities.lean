-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Observed

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Vive.Compiler.Correspondence.Lexical (Denials emitted)
open Interleaving

/-- The possible patterns on one ordered chain of launches. -/
def Pattern (keys missed : Denials) := missed = [] ∨ ∃ k ∈ keys, missed = [k]

theorem Launches.pattern (log : Launches keys items) : Pattern keys (Admission.denied items) := by
  induction log with
  | empty => exact .inl rfl
  | denied => exact .inr ⟨_,List.mem_cons_self,rfl⟩
  | granted _ ih =>
    rcases ih with e | ⟨k,mem,e⟩
    · exact .inl e
    · exact .inr ⟨k,List.mem_cons_of_mem _ mem,e⟩

namespace Catalog
variable (c : Catalog src compiled root target nominal) {id : Option String}

theorem pattern (h : id ∈ c.choices) : Pattern c.keys (c.caseKeys id) := by
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl rfl
  obtain ⟨name,member,rfl⟩ := List.mem_map.mp h
  exact .inr ⟨_,c.covered.mem_iff.mpr (List.mem_map.mpr ⟨name,member,rfl⟩),rfl⟩

theorem pick (p : Pattern c.keys missed) : ∃ id ∈ c.choices, c.caseKeys id = missed := by
  rcases p with rfl | ⟨k,mem,rfl⟩
  · exact ⟨none,List.mem_cons_self,rfl⟩
  obtain ⟨name,seen,rfl⟩ := List.mem_map.mp (c.covered.mem_iff.mp mem)
  exact ⟨some name,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,seen,rfl⟩),rfl⟩

/-- Possible return packets with their complete final memories,
    over all launch choices and interleavings of the real host. -/
theorem outcomes_iff {driver : Hosted.Driver σ} (valid : c.assumptions xs mem) :
    (∃ missed, Pattern c.keys missed ∧ Produced src root policy missed xs mem value final) ↔
      ∃ vote, Executes c.original policy driver cfg host vote xs mem value final := by
  constructor
  · rintro ⟨missed,allowed,source⟩
    obtain ⟨id,hit,rfl⟩ := c.pick allowed
    exact ⟨_,(Instance.fixed_iff (c.instances id hit) (valid id hit)).mp source⟩
  · rintro ⟨vote,align,ticks,slots,_,_,world,run,rfl,fields,_⟩
    obtain ⟨log,_,calls,⟨v,out,answer,shape,vals,_⟩,_⟩ := c.completed align valid run
    obtain ⟨tag,rfl⟩ := Machine.Stop.returned.inj shape
    exact ⟨_,calls.pattern,(emitted.unique vals fields tag.symm) ▸ answer⟩

end Catalog

end ViveProofs.Scheduling.Admission
