-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Positions.Arms

/-! The direct aggregate and Result subcomponents form a well-founded
    relation. Each projected field belongs to this relation. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

open Order

def Nested (e : TypeEnv) (child parent : Ty) := child ∈ members e parent

theorem empty_members (h : ¬Vertex e n) : members e (.named n) = #[] := by
  have rec_ : n ∉ e.records := fun m => h (.inl m)
  have sum : n ∉ e.sums := fun m => h (.inr m)
  have kind : e.isRecord (.named n) = false := by simpa [TypeEnv.isRecord,Std.HashMap.mem_iff_contains] using rec_
  simp [members,kind,TypeEnv.alternatives,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_eq_none sum]

private theorem nested (t : Ty) (uses : ∀ k, Uses t k → Vertex e k → Acc (Nested e) (.named k)) : Acc (Nested e) t := by
  induction t with
  | named n =>
    by_cases key : Vertex e n
    · exact uses _ (uses_name.mpr rfl) key
    exact Acc.intro _ (by simp [Nested,empty_members key])
  | result a b l r =>
    apply Acc.intro
    intro c mem
    have either : c = a ∨ c = b := by simpa [Nested,members,TypeEnv.isRecord,TypeEnv.alternatives] using mem
    rcases either with rfl|rfl
    · exact l (fun k x => uses k (uses_result.mpr (.inl x)))
    · exact r (fun k x => uses k (uses_result.mpr (.inr x)))
  | _ => exact Acc.intro _ (by simp [Nested,members,TypeEnv.isRecord,TypeEnv.alternatives])

/-- The complete structural expansion is well-founded even when the
    reader follows every field and result arm through the cache. -/
theorem nesting (wf : WellFounded (Dependency e)) : WellFounded (Nested e) := by
  have named (n : String) : Acc (Nested e) (.named n) := by
    induction n using wf.induction with
    | h n ih =>
      exact Acc.intro _ fun t m => nested t (fun k use_ key => ih k (depends m use_ key))
  exact ⟨fun t => nested t (fun k _ _ => named k)⟩

theorem Certified.nesting (c : Certified e) : WellFounded (Nested e) := Representation.nesting c.order.finite

open Positions

theorem position_origin (has : f ∈ fieldsAt e start fs) : (f.name,f.type) ∈ fs := by
  obtain ⟨i,loc⟩ := Array.mem_iff_getElem?.mp has
  rw [field_at] at loc
  obtain ⟨v,key,rfl⟩ := Option.map_eq_some.mp loc
  exact Array.mem_of_getElem? key

theorem record_inside {e : TypeEnv} {field : Field} (kind : e.isRecord ty) (hit : field ∈ recordFields e ty) :
    Nested e field.type ty := by
  have m := position_origin hit
  rw [Nested,members,if_pos kind]
  exact Array.mem_map.mpr ⟨_,m,rfl⟩

theorem variant_inside {e : TypeEnv} {field : Field} (no : e.isRecord ty = false) (arm : a ∈ arms e ty) (hit : field ∈ a.fields) :
    Nested e field.type ty := by
  obtain ⟨i,loc⟩ := Array.mem_iff_getElem?.mp arm
  rw [arm_at] at loc
  obtain ⟨v,key,rfl⟩ := Option.map_eq_some.mp loc
  have m := position_origin hit
  have elm : field.type ∈ (numbered v.2).map Prod.snd := Array.mem_map.mpr ⟨_,m,rfl⟩
  rw [unnumber] at elm
  rw [Nested,members,no]
  exact Array.mem_flatMap.mpr ⟨_,Array.mem_of_getElem? key,elm⟩

end ViveProofs.Surface.Layout.Representation
