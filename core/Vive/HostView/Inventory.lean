-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.HostView.Schema

namespace Vive.HostView.Schema
open Core Analysis.Reachable

def Names (t : Ty) (n : String) := t = .host (.record n) ∨ t = .host (.slice (.record n))

/-- Follow record and slice views from a required input type, then
    through the fields of the last declaration of each reached name. -/
inductive Uses (rs : List Record) (start : Ty → Prop) : String → Prop where
  | root (used : start t) (named : Names t n) : Uses rs start n
  | nested (path : Uses rs start n) (row : (catalog rs)[n]? = some r)
      (field : f ∈ r.fields) (named : Names f.ty child) : Uses rs start child

noncomputable def select (rs : List Record) (used : String → Prop) := by
  classical exact rs.filter fun r => decide (used r.name)

theorem mem_select : r ∈ select rs used ↔ r ∈ rs ∧ used r.name := by
  classical simp [select]

private theorem name_iff : recordName? t = some n ↔ Names t n := by
  constructor
  · unfold recordName?
    split <;> simp [Names]
  · rintro (rfl|rfl) <;> rfl

private abbrev next (rows : Catalog) (n : String) : Except String (List String) := .ok (children rows n)

private theorem children_iff : x ∈ children rows n ↔ ∃ r, rows[n]? = some r ∧ ∃ f ∈ r.fields, Names f.ty x := by
  unfold children
  cases rows[n]? <;> simp [name_iff,List.mem_filterMap]

private theorem uses_iff {ts : List Ty} (match_ : ∀ t, t ∈ ts ↔ start t) :
    Reach (ts.filterMap recordName?) (next (catalog rs)) n ↔ Uses rs start n := by
  constructor
  · intro h
    induction h with
    | root m =>
      obtain ⟨t,used,named⟩ := List.mem_filterMap.mp m
      exact .root ((match_ t).mp used) (name_iff.mp named)
    | step _ ok m ih =>
      cases Except.ok.inj ok
      obtain ⟨_,row,_,field,name⟩ := children_iff.mp m
      exact .nested ih row field name
  · intro h
    induction h with
    | root used name => exact .root (List.mem_filterMap.mpr ⟨_,(match_ _).mpr used,name_iff.mpr name⟩)
    | nested _ row field name ih =>
      exact .step ih rfl (children_iff.mpr ⟨_,row,_,field,name⟩)

private theorem finite (roots : List String) (rows : Catalog) :
    ∃ order, reachableFromRoots roots (next rows) = .ok order := by
  let fields := rows.toList.flatMap fun p => p.2.fields.filterMap fun f => recordName? f.ty
  refine admits_iff_finite_solution.mpr ⟨roots++fields,fun _ h => List.mem_append_left _ h,?_⟩
  intro n _
  refine ⟨_,rfl,fun x hx => List.mem_append_right _ ?_⟩
  obtain ⟨r,row,f,field,name⟩ := children_iff.mp hx
  exact List.mem_flatMap.mpr ⟨(n,r),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr row,
    List.mem_filterMap.mpr ⟨f,field,name_iff.mpr name⟩⟩

theorem emitted (same : ∀ t, t ∈ ts ↔ start t) : schema rs ts = select rs (Uses rs start) := by
  classical
  obtain ⟨_,run⟩ := finite (ts.filterMap recordName?) (catalog rs)
  obtain ⟨_,actual,trace⟩ := foldFromRoots_of_order (inspect := id) (getCalls := next (catalog rs))
    (add := fun _ _ => ()) (start := ()) run
  have exact_ := (reachableFromRoots_exact run).2.1
  by_cases empty : (ts.filterMap recordName?).isEmpty
  · have absent (n) : ¬ Reach [] (next (catalog rs)) n := by
      intro h
      induction h <;> simp_all
    simp [schema, select, ← uses_iff same, List.isEmpty_iff.mp empty, absent]
  unfold schema select
  simp only [empty, Bool.false_eq_true, ↓reduceIte,actual]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  rw [trace.1,List.contains_iff_mem,decide_eq_true_eq,exact_,uses_iff same]

theorem emitted_iff (same : ∀ t, t ∈ ts ↔ start t) : r ∈ schema rs ts ↔ r ∈ rs ∧ Uses rs start r.name := by
  rw [emitted same,mem_select]

end Vive.HostView.Schema
