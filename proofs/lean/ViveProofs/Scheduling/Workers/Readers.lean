-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Workers.Sharing
import ViveProofs.Scheduling.Workers.Agreement
import ViveProofs.Scheduling.Scope.Windows.Frontend

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Effects (typeView bodyView)

theorem read_scope (effects : Effects.CheckedEffects units pub m) (ok : validate m = .ok ())
    (member : f ∈ m.functions) (body : checkedStatements f = some xs) (site : Scope.Within xs group raw) :
    ∃ before mode, checkScope m.types f xs before group raw = .ok mode := by
  have marked := Scope.Windows.scope_marked effects member body site
  obtain ⟨st,hit,at_⟩ := site
  obtain ⟨i,index⟩ := Array.mem_iff_getElem?.mp hit
  obtain ⟨roots,ran⟩ := validated_roots ok
  obtain ⟨mode,_,_,check,_⟩ := Scope.Windows.roots_at ran member marked body index at_
  exact ⟨_,mode,check⟩

theorem checked_views (ok : checkScope types f xs before group raw = .ok mode)
    (plan : Scope.Parsed group raw s) (reads : partition? s = none) :
    checkViews types f group s.workers = .ok () := by
  unfold checkScope at ok
  obtain ⟨actual,parsed,ok⟩ := Vive.Core.Result.bind_ok ok
  have source := (Scope.scope_iff (path := f.path)).mpr plan
  cases Except.ok.inj (source.symm.trans parsed)
  obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok
  simp only [reads,pure_bind] at ok
  obtain ⟨_,view,_⟩ := Vive.Core.Result.bind_ok ok
  exact view

/-- At every readonly scope in the returned module the full list of
    workers uses the shared-root policy against the returned type
    and binding tables. -/
theorem frontend_captures (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (body : checkedStatements f = some xs) (site : Scope.Within xs group raw)
    (plan : Scope.Parsed group raw s) (reads : partition? s = none) :
    ReadPolicy front.checked.types f s.workers := by
  obtain ⟨m,validated,effects,same⟩ := (Effects.ordinary_frontend ok (Effects.ordinary_of_member ok member)).validation
  obtain ⟨parent,pm,eq,_⟩ := same.member member
  have before : checkedStatements parent = some xs := by
    change checkedStatements (bodyView parent) = some xs
    rw [eq]
    exact body
  obtain ⟨_,_,check⟩ := read_scope effects validated pm before site
  have ran := checked_views check plan reads
  rw [←checkViews_view,same.1,eq,checkViews_view] at ran
  exact (check_views_iff ..).mp ran

end ViveProofs.Scheduling.Workers
