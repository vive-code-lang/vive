-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Requirements
import Vive.Core.Typing.Growth

/-! The nominal parameter-flow condition bounds the concrete layouts
    of recursive generic records. The layouts visible through a virtual
    table enter the same finite vocabulary as roots. -/
namespace Vive.Core.Native.Layout
open Typing.Nominals (Admitted Shapes parts finite_types)

private def methods (rs : List Record) := rs.flatMap fun r => r.vtable.flatMap fun m => m.2.filterMap methodLayout?

private theorem closed {types : List Ty} (s : Shapes rs (roots++methods rs) types) (h : t ∈ types) (use_ : Child rs t u) : u ∈ types := by
  cases t
  case named n args =>
    obtain ⟨r,row,_,field|method⟩ := use_
    · obtain ⟨_,m,rfl⟩ := field
      exact s.fieldsAt h row m
    · obtain ⟨_,m,slot,k,layout⟩ := method
      have mem := List.mem_of_find?_eq_some row
      exact s.initial (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,mem,List.mem_flatMap.mpr ⟨_,m,List.mem_filterMap.mpr ⟨slot,k,layout⟩⟩⟩))
  all_goals apply s.components _ h; simpa [parts,Child] using use_

theorem bounded_types (ok : Admitted rs) (roots : List Ty) :
    ∃ types, roots ⊆ types ∧ ∀ t ∈ types, ∀ u, Child rs t u → u ∈ types := by
  obtain ⟨rank,limit,r,b⟩ := ok.ranks
  obtain ⟨ts,s⟩ := finite_types r b (roots ++ methods rs)
  exact ⟨ts,fun _ h => s.initial (List.mem_append_left _ h),fun _ h _ e => closed s h e⟩

theorem finite_required (ok : Admitted rs) (roots : List Ty) :
    ∃ types : List Ty, ∀ t, t ∈ types ↔ Required rs roots t := by
  classical
  obtain ⟨ts,s,closed_⟩ := bounded_types ok roots
  have contained (t) (h : Required rs roots t) : t ∈ ts := by
    induction h with
    | root m => exact s m
    | child _ e ih => exact closed_ _ ih _ e
  exact ⟨ts.filter (fun t => decide (Required rs roots t)),fun t => by simp; exact contained t⟩

def Complete (rs : List Record) (roots : List Ty) := ∀ t, Required rs roots t → Represented rs t

theorem complete (ok : Admitted p.records) : Resolved p roots ↔ Complete p.records roots := by
  constructor
  · intro h t m
    obtain ⟨_,run⟩ := reachableTypes_iff.mpr h
    have v := reachableTypes_exact run
    obtain ⟨cs,read,_⟩ := v.closed t (v.required.mpr m)
    exact represented.mp ⟨cs,read⟩
  · intro h
    obtain ⟨ts,eq⟩ := finite_required ok roots
    exact resolved_iff.mpr ⟨ts,fun _ m => (eq _).mpr (.root m),fun t m =>
      ⟨h t ((eq t).mp m),fun _ e => (eq _).mpr (.child ((eq t).mp m) e)⟩⟩

end Vive.Core.Native.Layout
