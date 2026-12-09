-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Requirements
import Vive.Core.Typing.Growth

/-! The nominal parameter-flow condition bounds the concrete layouts
    of recursive generic records. The layouts visible through a virtual
    table enter the same finite vocabulary as roots. -/
namespace Vive.Core.Native.Layout
open Typing.Nominals (Admitted Shapes parts finite_types)

private def methods (rs : List Record) := rs.flatMap fun r => r.vtable.flatMap fun m => m.2.filterMap methodLayout?

private theorem closed {types : List Ty} (s : Shapes rs (roots++methods rs) types) (h : t ∈ types) (use_ : Child rs t u) (ordinary : ∀ n e, t ≠ .arrayPrefix n e) : u ∈ types := by
  cases t
  case arrayPrefix n e => exact (ordinary n e rfl).elim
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
  let arrays := ts.filterMap fun | .arrayPrefix n e => some (Ty.array n e) | _ => none
  refine ⟨ts ++ arrays,fun _ h => List.mem_append_left _ (s.initial (List.mem_append_left _ h)),?_⟩
  intro t ht u hu
  rcases List.mem_append.mp ht with h | h
  · by_cases cursor : ∃ n e, t = .arrayPrefix n e
    · obtain ⟨n,e,rfl⟩ := cursor
      cases hu
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,h,rfl⟩)
    · exact List.mem_append_left _ (closed s h hu (by simpa using cursor))
  obtain ⟨x,prior,eq⟩ := List.mem_filterMap.mp h
  split at eq <;> try contradiction
  cases Option.some.inj eq
  cases hu
  exact List.mem_append_left _ (s.components _ prior List.mem_cons_self)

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
