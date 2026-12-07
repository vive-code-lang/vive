-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Provenance
import Vive.Core.Typing.Operands
import Vive.Core.Result.Lists

/-! Readonly positions identify live inputs. When validation specializes
    the call graph for safety analysis, the original declaration inventory
    remains present with the same argument headers. -/
namespace Vive.Core.ScalarInputs
open Result Typing

def LiveRequests (d : Proc) := ∀ i ∈ d.requiredReadOnly, Found d.args[i]? fun s => s.live

def Declared (g : Checked) := ∀ q ∈ g.procs, LiveRequests q.decl

theorem checked_positions (ok : checkRequiredReadOnly g = .ok ()) : Declared g := by
  unfold checkRequiredReadOnly at ok
  simp only [bind_pure] at ok
  obtain ⟨_,scan,_⟩ := bind_ok ok
  apply each (p := fun q => LiveRequests q.decl) scan
  intro proc _ _ h
  obtain ⟨_,run,h⟩ := bind_ok h
  cases h
  refine ⟨⟨_,rfl⟩,?_⟩
  apply each (p := fun i => Found proc.decl.args[i]? fun s => s.live) run
  intro index _ _ h
  split at h <;> try contradiction
  rename_i arg found
  rw [List.getElem?_toArray] at found
  split at h <;> try contradiction
  rename_i live
  split at h <;> try contradiction
  cases h
  exact ⟨⟨_,rfl⟩,arg,found,live⟩

private theorem original (prepared : AdmissionInstances.prepare p inst src = .ok (q,refs,names)) :
    Declared q → Declared p := by
  simp only [AdmissionInstances.prepare,pure_bind] at prepared
  split at prepared
  · cases prepared; exact id
  obtain ⟨_,_,prepared⟩ := bind_ok prepared
  cases prepared
  intro inspected x hit
  have live := inspected _ (List.mem_append_left _ (List.mem_map_of_mem hit))
  exact live

end Vive.Core.ScalarInputs

namespace Vive.Core
open Result

theorem Admission.validated_positions (prepared : prepareBindings p mode imports memo except = .ok unit)
    (done : checkBindings p mode finish imports memo except = .ok res) : ScalarInputs.Declared unit.checked := by
  unfold checkBindings at done
  obtain ⟨u,start,done⟩ := bind_ok done
  cases Except.ok.inj (start.symm.trans prepared)
  cases route : unit.checked.methods.preparesInstances || unit.checked.needsLogicalInstances
  all_goals simp only [route, Bool.false_eq_true, if_false, if_true, pure_bind] at done
  · obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,_,done⟩ := bind_ok done
    obtain ⟨_,hit,_⟩ := bind_ok done
    exact ScalarInputs.checked_positions hit
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,done⟩ := bind_ok done
  obtain ⟨_,_,batch⟩ := bind_ok done
  obtain ⟨⟨_,_,_⟩,src,batch⟩ := bind_ok batch
  obtain ⟨_,_,batch⟩ := bind_ok batch
  obtain ⟨_,hit,_⟩ := bind_ok batch
  exact ScalarInputs.original src (ScalarInputs.checked_positions hit)

theorem check_readonly (done : check p = .ok out) : ScalarInputs.Declared out := by
  obtain ⟨_,ready,rfl⟩ := check_prepared done
  unfold check withChecked withCheckedBindings at done
  exact Admission.validated_positions ready done

theorem KeyLower.ConcreteImage.recheck_readonly {img : KeyLower.ConcreteImage}
    (done : img.recheck = .ok out) : ScalarInputs.Declared out := by
  obtain ⟨_,ready,rfl⟩ := img.recheck_prepared done
  exact Admission.validated_positions ready done

end Vive.Core
