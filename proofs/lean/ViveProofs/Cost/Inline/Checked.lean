-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Acyclic
import ViveProofs.Cost.Inline.Publication
import Vive.Core.Check.Growth

/-! Both declaration-order passes establish well-founded inline storage for every instantiation. The property holds for each checked or concretely rechecked record inventory. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

theorem ordered (unique : (rs.map Record.name).Nodup) (h : Check.orderRecords rs ids = .ok sorted) :
    Layouts rs := by
  cases fast : Check.dependencyLevels rs
  · simp only [Check.orderRecords,fast] at h
    obtain ⟨_,hit,_⟩ := Result.bind_ok h
    exact resolved unique hit
  exact dependency unique fast

theorem records (run : Check.checkRecords p = .ok sorted) : Layouts p.records := by
  have unique := Check.records_distinct run
  obtain ⟨_,_,rest⟩ := Result.bind_ok run
  obtain ⟨_,_,order_⟩ := Result.bind_ok rest
  exact ordered unique order_

theorem declarations (read : Check.checkDeclarations p locals concreteImage = .ok rs) : Layouts rs := by
  obtain ⟨_,checked_⟩ := Check.records_checked read
  exact (records checked_).reorder (Check.declaration_lookup read)

theorem prepared (run : Admission.prepareBindings p mode imports memo excluded = .ok unit) :
    Layouts unit.checked.records := by
  obtain ⟨_,_,_,_,decl⟩ := Admission.prepared_records run
  exact declarations decl

theorem checked (run : check p = .ok out) : Layouts out.records := by
  obtain ⟨_,read_,rfl⟩ := check_prepared run
  exact prepared read_

theorem rechecked {img : KeyLower.ConcreteImage} (run : img.recheck = .ok out) : Layouts out.records := by
  obtain ⟨_,read_,rfl⟩ := img.recheck_prepared run
  exact prepared read_

end ViveProofs.Cost.Inline
