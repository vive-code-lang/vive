-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.NominalGrowth
import Vive.Core.Check.Provenance
import Vive.Core.Typing.Contracts

/-! Record growth is established when declarations are prepared.
    Procedure growth is established for that same revision at admission.
    The results apply to direct checks and concrete rechecks. -/
namespace Vive.Core

namespace Admission

theorem prepared_nominals (read_ : prepareBindings p mode imports memo excluded = .ok unit) :
    Typing.Nominals.Admitted unit.checked.records := by
  obtain ⟨_,_,_,_,decl⟩ := prepared_records read_
  exact Check.records_admitted decl

theorem native_growth (accepted : checkBindings p mode finish imports memo excluded = .ok result)
    (read_ : prepareBindings p mode imports memo excluded = .ok unit) :
    finiteNativeInstantiations unit.checked = .ok () := by
  obtain ⟨_,prepared,run⟩ := Result.bind_ok accepted
  cases Except.ok.inj (prepared.symm.trans read_)
  obtain ⟨_,hit,_⟩ := Result.bind_ok run
  exact hit

theorem native_methods (accepted : checkBindings p mode finish imports memo excluded = .ok result)
    (read_ : prepareBindings p mode imports memo excluded = .ok unit) :
    ∃ xs, unit.checked.methodInstances unit.checked.needsLogicalInstances = .ok xs := by
  obtain ⟨_,prepared,run⟩ := Result.bind_ok accepted
  cases Except.ok.inj (prepared.symm.trans read_)
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  dsimp only at run
  split at run
  · simp only [pure_bind] at run
    obtain ⟨xs,hit,_⟩ := Result.bind_ok run
    exact ⟨xs,hit⟩
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨xs,hit,_⟩ := Result.bind_ok run
  exact ⟨xs,hit⟩

end Admission

theorem check_methods (done : check p = .ok out) : ∃ xs, out.methodInstances out.needsLogicalInstances = .ok xs := by
  obtain ⟨_,read_,rfl⟩ := check_prepared done
  unfold check withChecked withCheckedBindings at done
  exact Admission.native_methods done read_

theorem KeyLower.ConcreteImage.recheck_methods {img : KeyLower.ConcreteImage} (done : img.recheck = .ok out) :
    ∃ xs, out.methodInstances out.needsLogicalInstances = .ok xs := by
  obtain ⟨_,read_,rfl⟩ := img.recheck_prepared done
  exact Admission.native_methods done read_

theorem check_nominals (done : check p = .ok out) : Typing.Nominals.Admitted out.records := by
  obtain ⟨u,read_,rfl⟩ := check_prepared done
  exact Admission.prepared_nominals read_

theorem check_growth (done : check p = .ok out) : finiteNativeInstantiations out = .ok () := by
  obtain ⟨u,read_,rfl⟩ := check_prepared done
  unfold check withChecked withCheckedBindings at done
  exact Admission.native_growth done read_

theorem KeyLower.ConcreteImage.recheck_nominals {img : KeyLower.ConcreteImage} (done : img.recheck = .ok out) :
    Typing.Nominals.Admitted out.records := by
  obtain ⟨u,read_,rfl⟩ := img.recheck_prepared done
  exact Admission.prepared_nominals read_

theorem KeyLower.ConcreteImage.recheck_growth {img : KeyLower.ConcreteImage} (done : img.recheck = .ok out) :
    finiteNativeInstantiations out = .ok () := by
  obtain ⟨u,read_,rfl⟩ := img.recheck_prepared done
  exact Admission.native_growth done read_

/-- Both worklists for structural permissions and sharing finish for every
    starting set of obligations in a compiler-checked graph. -/
theorem check_contracts (done : check p = .ok out) (notes : Typing.Notes) :
    ∃ result, Typing.Contracts.collect out notes = .ok result :=
  Typing.Contracts.terminates (check_nominals done) notes

end Vive.Core
