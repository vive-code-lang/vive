-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Authority
import Vive.Core.Check.Provenance
import Vive.Core.Result.Lists

/-! The grant table of every worker on the scheduled admission
    path is the principal protocol assignment for the exact fault
    set computed by the production compiler. -/
namespace Vive.Core.Capabilities

def scheduled (p : Checked) := p.procs.any usesSchedule

structure Solved (p : Checked) (faulty : List String) : Prop where
  names : p.faultingProcs = .ok faulty
  visits : ∀ q ∈ p.procs, ∃ held, states p (.ofList faulty) q = .ok held

theorem Solved.grants {names : List String} (ok : Solved p names) (mem : q ∈ p.procs) :
    ∃ held, states p (.ofList names) q = .ok held ∧ Typing.Protocols p q held (.ofList names) ∧
      ∀ i : Nat, held[i]? = (Typing.Authority.infer p q (.ofList names)).val[i]? := by
  obtain ⟨held,run⟩ := ok.visits q mem
  exact ⟨held,run,states_protocols run,fun _ => by rw [Typing.Authority.infer_eq run]⟩

theorem solved (hit : check p = .ok ()) (required : scheduled p) : ∃ names, Solved p names := by
  unfold scheduled at required
  unfold check at hit
  simp only [required,if_true,pure_bind] at hit
  obtain ⟨names,faults,visit⟩ := Result.bind_ok hit
  obtain ⟨_,loop,_⟩ := Result.bind_ok visit
  refine ⟨names,faults,Result.each loop ?_⟩
  intro q prev ack ok
  obtain ⟨_,state,done⟩ := Result.bind_ok ok
  obtain ⟨row,state,_⟩ := Result.bind_ok state
  exact ⟨⟨_,(Except.ok.inj done).symm⟩,row,state⟩

theorem admitted (hit : Vive.Core.check p = .ok checked) : check checked = .ok () := by
  unfold Vive.Core.check withChecked withCheckedBindings at hit
  obtain ⟨_,_,_,_,granted,rfl⟩ := Admission.prepared_schedule hit
  exact granted

theorem rechecked {img : KeyLower.ConcreteImage} (hit : img.recheck = .ok checked) : check checked = .ok () := by
  obtain ⟨_,_,_,_,granted,rfl⟩ := Admission.prepared_schedule hit
  exact granted

theorem checked_grants (src : Vive.Core.check program = .ok p) (effects : scheduled p) : ∃ names, Solved p names :=
  solved (admitted src) effects

theorem rechecked_grants {img : KeyLower.ConcreteImage} (src : img.recheck = .ok p) (effects : scheduled p) :
    ∃ names, Solved p names := solved (rechecked src) effects

end Vive.Core.Capabilities
