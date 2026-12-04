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

theorem records_in (run : Check.checkRecords p = .ok sorted) (embed : Embeds p.records target) :
    Supplies p.records target := by
  have unique := Check.records_distinct run
  obtain ⟨_,_,rest⟩ := Result.bind_ok run
  obtain ⟨_,_,order_⟩ := Result.bind_ok rest
  exact ordered_in unique order_ embed

theorem records (run : Check.checkRecords p = .ok sorted) : Layouts p.records :=
  (records_in run (.self (Check.records_distinct run))).layouts

theorem declarations_in (read : Check.checkDeclarations p locals concreteImage = .ok rs)
    (embed : Embeds rs target) : Supplies rs target := by
  obtain ⟨_,checked_⟩ := Check.records_checked read
  have order := Check.declaration_records read
  have good := records_in checked_ (fun _ m => embed _ (order.symm.subset m))
  exact fun _ m => good _ (order.subset m)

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
