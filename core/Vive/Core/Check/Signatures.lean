-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallableOrder
import Vive.Core.Check.Nominals

/-! Callable signatures checked in the intermediate unit survive
    resolution, allocation and registration in the final procedure. -/

namespace Vive.Core

namespace Admission

private theorem metadata (hit : contract q = declaredContract rs d) :
    q.nativeLeaf = d.nativeLeaf ∧ q.isMethod = d.isMethod ∧ q.params = d.params := by
  unfold declaredContract at hit
  split at hit
  all_goals
    have leaf := congrArg Proc.nativeLeaf hit
    have method := congrArg Proc.isMethod hit
    have params := congrArg Proc.params hit
    exact ⟨leaf,method,params⟩

theorem Origin.Produces.method_parameter {o : Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) :
    q.decl.params.isEmpty = false := by
  obtain ⟨d,h,same⟩ := done.contract member
  obtain ⟨l,m,args⟩ := metadata same
  rw [l] at leaf
  rw [m] at method
  rw [args]
  exact Check.method_parameter (Check.local_decl (Check.declaration_local done.declarations h)).1 leaf method

private theorem from_argument (hit : contract q = declaredContract rs d) (arg : a ∈ q.args) :
    ∃ s ∈ d.args, s.ty = a.ty := by
  have keys := congrArg Proc.args hit
  unfold declaredContract at keys
  split at keys
  · change q.args = d.args at keys
    exact ⟨a,keys ▸ arg,rfl⟩
  change q.args = d.args.map (Slot.resolveUses rs) at keys
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp (keys ▸ arg)
  exact ⟨s,h,rfl⟩

theorem Origin.Produces.source_argument {o : Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (arg : a ∈ q.decl.args) :
    Typing.SlotType p.records q.decl.params a.ty := by
  obtain ⟨d,h,same⟩ := done.contract member
  obtain ⟨s,k,ty⟩ := from_argument same arg
  rw [← done.records, (metadata same).2.2,← ty]
  exact Check.declaration_type done.declarations h (List.mem_append_left _ k)

theorem Origin.Produces.lookup {o : Origin} (done : o.Produces p concrete excluded checked) :
    Check.SameLookup p.records checked.records := by
  rw [done.image,Methods.inherit_records,ByteLiterals.intern_records,← done.records]
  exact Check.declaration_lookup done.declarations

theorem Origin.Produces.argument {o : Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (arg : a ∈ q.decl.args) :
    Typing.SlotType checked.records q.decl.params a.ty := by
  rw [← done.lookup.slot]
  exact done.source_argument member arg

theorem records_distinct (done : prepareBindings p recheck imports memo excluded = .ok unit) :
    (unit.checked.records.map Record.name).Nodup := by
  obtain ⟨source,_,_,_,declared⟩ := prepared_records done
  obtain ⟨_,ok⟩ := Check.records_checked declared
  exact ((Check.declaration_records declared).map Record.name).nodup_iff.mpr (Check.records_distinct ok)

theorem nominals_iff (done : prepareBindings p recheck imports memo excluded = .ok unit) :
    (∀ r ∈ unit.checked.records, Typing.Nominal unit.checked.records r) ↔ ∀ r ∈ p.records, Check.CaseShape r := by
  obtain ⟨source,_,same,_,declared⟩ := prepared_records done
  rw [← same]
  exact Check.declaration_nominal_iff declared

theorem nominal_types (done : prepareBindings p recheck imports memo excluded = .ok unit) :
    ∀ r ∈ unit.checked.records, Typing.Nominal unit.checked.records r := by
  obtain ⟨_,_,_,_,declared⟩ := prepared_records done
  exact (Check.declaration_nominal_iff declared).mpr (Check.variant_shapes declared)

end Admission

theorem check_method_parameter (done : check p = .ok checked) (member : q ∈ checked.procs)
    (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) : q.decl.params.isEmpty = false := by
  obtain ⟨_,made⟩ := check_bodies done
  exact made.method_parameter member leaf method

theorem KeyLower.ConcreteImage.recheck_method_parameter {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) (member : q ∈ checked.procs)
    (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) : q.decl.params.isEmpty = false := by
  obtain ⟨_,made⟩ := image.recheck_bodies done
  exact made.method_parameter member leaf method

theorem check_records_distinct (done : check p = .ok checked) :
    (checked.records.map Record.name).Nodup := by
  obtain ⟨_,prepared,rfl⟩ := check_prepared done
  exact Admission.records_distinct prepared

theorem KeyLower.ConcreteImage.recheck_records_distinct {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) : (checked.records.map Record.name).Nodup := by
  obtain ⟨_,prepared,rfl⟩ := image.recheck_prepared done
  exact Admission.records_distinct prepared

/-- Ordinary admission establishes the nominal rules exactly when
    its input variant tables correctly count distinct tags' fields. -/
theorem check_nominals_iff (done : check p = .ok checked) :
    (∀ r ∈ checked.records, Typing.Nominal checked.records r) ↔ ∀ r ∈ p.records, Check.CaseShape r := by
  obtain ⟨_,prepared,rfl⟩ := check_prepared done
  exact Admission.nominals_iff prepared

theorem KeyLower.ConcreteImage.recheck_nominals_iff {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) :
    (∀ r ∈ checked.records, Typing.Nominal checked.records r) ↔ ∀ r ∈ image.program.records, Check.CaseShape r := by
  obtain ⟨_,prepared,rfl⟩ := image.recheck_prepared done
  exact Admission.nominals_iff prepared

theorem check_nominal_types (done : check p = .ok checked) :
    ∀ r ∈ checked.records, Typing.Nominal checked.records r := by
  obtain ⟨_,ready,rfl⟩ := check_prepared done
  exact Admission.nominal_types ready

theorem KeyLower.ConcreteImage.recheck_nominal_types {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) : ∀ r ∈ checked.records, Typing.Nominal checked.records r := by
  obtain ⟨_,ready,rfl⟩ := image.recheck_prepared done
  exact Admission.nominal_types ready

theorem check_argument (done : check p = .ok checked) (member : q ∈ checked.procs) (arg : a ∈ q.decl.args) :
    Typing.SlotType checked.records q.decl.params a.ty := by
  obtain ⟨_,made⟩ := check_bodies done
  exact made.argument member arg

theorem KeyLower.ConcreteImage.recheck_argument {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) (member : q ∈ checked.procs) (arg : a ∈ q.decl.args) :
    Typing.SlotType checked.records q.decl.params a.ty := by
  obtain ⟨_,made⟩ := image.recheck_bodies done
  exact made.argument member arg

end Vive.Core
