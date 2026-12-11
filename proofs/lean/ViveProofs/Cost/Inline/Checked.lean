-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Acyclic
import ViveProofs.Cost.Inline.Publication
import Vive.Core.Check.Growth

/-! Both declaration-order passes establish well-founded inline storage for every instantiation. The property holds for each checked or concretely rechecked record inventory. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

theorem ordered_in (unique : (rs.map Record.name).Nodup) (h : Check.orderRecords rs ids = .ok sorted)
    (embed : Embeds rs target) : Supplies rs target := by
  cases fast : Check.dependencyLevels rs
  · simp only [Check.orderRecords,fast] at h
    obtain ⟨_,hit,_⟩ := Result.bind_ok h
    exact resolved_in embed hit
  exact dependency_in unique fast embed

theorem ordered (unique : (rs.map Record.name).Nodup) (h : Check.orderRecords rs ids = .ok sorted) :
    Layouts rs := (ordered_in unique h (.self unique)).layouts

theorem records (scope : Check.CheckedRecords source sorted) : Layouts source :=
  ordered scope.distinct scope.order

theorem declarations_in (read : Check.checkDeclarations p locals concreteImage = .ok rs)
    (embed : Embeds rs target) : Supplies rs target := by
  have scope := Check.records_checked read
  have good := ordered_in scope.distinct scope.order (fun _ m => embed _ (scope.perm.symm.subset m))
  exact fun _ m => good _ (scope.perm.subset m)

theorem declarations (read : Check.checkDeclarations p locals concreteImage = .ok rs) : Layouts rs :=
  let scope := Check.records_checked read
  (records scope).reorder scope.lookup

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
