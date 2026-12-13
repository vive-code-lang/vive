-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Finite
import Vive.Core.Requirements.Permissions

namespace Vive.Core.Native.Layout
open Ty (inlineFields)
open Typing.Nominals (Admitted Shapes finite_types)
open Analysis.Reachable (admits_iff_finite_solution)

/-- Embedding follows an array element or an inline field. Passing
    through a pointer or a store descriptor ends the inline path. -/
inductive Embeds (rs : List Record) : Ty → Prop where
  | owned (row : rs.find? (·.name == n) = some r) (host : r.isHostOwned) : Embeds rs (.named n args)
  | array (child : Embeds rs t) : Embeds rs (.array k t)
  | arrayPrefix (child : Embeds rs t) : Embeds rs (.arrayPrefix k t)
  | field (row : rs.find? (·.name == n) = some r) (value : r.isHostOwned = false)
      (member : f ∈ r.fieldsAt args) (child : Embeds rs f.ty) : Embeds rs (.named n args)

private theorem Embeds.hasHost (h : Embeds rs t) : ∃ r ∈ rs, r.isHostOwned := by
  induction h with
  | owned row host => exact ⟨_,List.mem_of_find?_eq_some row,host⟩
  | array _ ih | arrayPrefix _ ih | field _ _ _ _ ih => exact ih

private abbrev contents (rs : List Record) := ParamStep.children (inlineFields rs)

private theorem rejects (use_ : Embeds rs t) : ¬(t.collectParams (inlineFields rs)).isSome := by
  induction use_ with
  | owned lookup host =>
    intro h
    obtain ⟨ts,ok,_⟩ := Ty.collectParams_step h
    simp [ParamStep.children,inlineFields,lookup,host] at ok
  | array _ ih | arrayPrefix _ ih =>
    intro h
    obtain ⟨ts,ok,inside⟩ := Ty.collectParams_step h
    simp [ParamStep.children,inlineFields] at ok
    subst ts
    exact ih (inside _ List.mem_cons_self)
  | field lookup value mem _ ih =>
    intro h
    obtain ⟨ts,ok,inside⟩ := Ty.collectParams_step h
    simp [ParamStep.children,inlineFields,lookup,value] at ok
    subst ts
    exact ih (inside _ (List.mem_map_of_mem mem))

private theorem clear {ts : List Ty} (s : Shapes rs roots ts) (m : t ∈ ts) (safe : ¬Embeds rs t) :
    ∃ ys, contents rs t = .ok ys ∧ ∀ u ∈ ys, u ∈ ts ∧ ¬Embeds rs u := by
  cases t <;> try exact ⟨[],rfl,by simp⟩
  case array k t =>
    refine ⟨[t],rfl,?_⟩
    simpa using (show t ∈ ts ∧ ¬Embeds rs t from
      ⟨s.components _ m List.mem_cons_self,fun h => safe (.array h)⟩)
  case arrayPrefix k t =>
    refine ⟨[t],rfl,?_⟩
    simpa using (show t ∈ ts ∧ ¬Embeds rs t from
      ⟨s.components _ m List.mem_cons_self,fun h => safe (.arrayPrefix h)⟩)
  case named n args =>
    cases h : rs.find? (·.name == n)
    · exact ⟨[],by simp [contents,ParamStep.children,inlineFields,h],by simp⟩
    rename_i r
    have own : r.isHostOwned = false := Bool.eq_false_iff.mpr (fun bad => safe (.owned h bad))
    refine ⟨(r.fieldsAt args).map Field.ty,by simp [contents,ParamStep.children,inlineFields,h,own],?_⟩
    intro _ used
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp used
    exact ⟨s.fieldsAt m h mem,fun sub => safe (.field h own mem sub)⟩

private theorem accepts (bounded : Admitted rs) (safe : ¬Embeds rs t) :
    (t.collectParams (inlineFields rs)).isSome := by
  classical
  obtain ⟨rank,limit,r,b⟩ := bounded.ranks
  obtain ⟨ts,s⟩ := finite_types r b [t]
  let allowed := ts.filter fun u => decide (¬Embeds rs u)
  have inside (u) : u ∈ allowed ↔ u ∈ ts ∧ ¬Embeds rs u := by simp [allowed]
  refine Ty.collectParams_iff.mpr (admits_iff_finite_solution.mpr ⟨allowed,?_,?_⟩)
  · intro u h
    cases List.mem_singleton.mp h
    exact (inside _).mpr ⟨s.initial h,safe⟩
  · intro u h
    obtain ⟨m,no⟩ := (inside _).mp h
    obtain ⟨ys,ys_,all⟩ := clear s m no
    exact ⟨ys,ys_,fun _ hy => (inside _).mpr (all _ hy)⟩

theorem embeds_iff (bound : Admitted rs) : Ty.embedsHostOwned rs t ↔ Embeds rs t := by
  simp only [Ty.embedsHostOwned,Bool.and_eq_true,List.findM?_id,List.find?_isSome]
  constructor
  · rintro ⟨_,h⟩
    apply Classical.byContradiction
    intro no
    have yes := accepts bound no
    cases read : t.collectParams (inlineFields rs) <;> simp [read] at *
  · intro h
    refine ⟨⟨by cases h <;> rfl,h.hasHost⟩,?_⟩
    have no := rejects h
    cases read : t.collectParams (inlineFields rs) <;> simp [read] at *

def Available (rs : List Record) : Ty → Prop
  | .var _ => False
  | .named n args => ∃ r, rs.find? (·.name == n) = some r ∧
      if r.isHostOwned then r.hostBinding.isSome = true else ∀ f ∈ r.fieldsAt args, ¬Embeds rs f.ty
  | _ => True

theorem available (ok : Admitted rs) : Represented rs t ↔ Available rs t := by
  cases t <;> simp [Represented,Available,Bool.eq_false_iff,embeds_iff ok]

def Declared (rs : List Record) (roots : List Ty) := ∀ t, Required rs roots t → Available rs t

theorem declared (ok : Admitted p.records) : Resolved p roots ↔ Declared p.records roots := by
  simp only [complete ok,Complete,Declared,available ok]

end Vive.Core.Native.Layout
