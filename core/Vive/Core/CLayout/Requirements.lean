-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Inventory

namespace Vive.Core.Native.Layout

/-- A nominal value needs a known declaration. An opaque host provides
    a binding; an ordinary value provides fields that can live inline. -/
def Represented (rs : List Record) : Ty → Prop
  | .var _ => False
  | .named n args => ∃ r, rs.find? (·.name == n) = some r ∧
      if r.isHostOwned then r.hostBinding.isSome = true else ∀ f ∈ r.fieldsAt args, f.ty.embedsHostOwned rs = false
  | _ => True

/-- Fields, method parameters with visible layouts and container elements
    determine the child layouts. A bound host object has its own storage. -/
def Child (rs : List Record) (t u : Ty) : Prop :=
  match t with
  | .arrayPrefix n e => u = .array n e
  | .view _ e | .array _ e | .destinations e | .destination e | .cell e | .buf e
      | .slots e | .compact e | .ref e | .slice e => u = e
  | .named n args => ∃ r, rs.find? (·.name == n) = some r ∧ r.isHostOwned = false ∧
      ((∃ f ∈ r.fieldsAt args, f.ty = u) ∨ ∃ method ∈ r.vtable, ∃ slot ∈ method.2, methodLayout? slot = some u)
  | _ => False

attribute [local simp] recordDependencies

set_option maxHeartbeats 500000 in
theorem represented : (∃ ts, typeDependencies p t = .ok ts) ↔ Represented p.records t := by
  cases t <;> try solve | simp [Represented,typeDependencies,pure,Except.pure,throw,throwThe]
  rename_i n args
  cases h : p.records.find? (·.name == n)
  · simp [Represented,typeDependencies,h,throw,throwThe]
  rename_i r
  cases own : r.isHostOwned
  · cases bad : (r.fieldsAt args).any (fun f => f.ty.embedsHostOwned p.records)
    · simp [Represented,typeDependencies,bind,Except.bind,h,own,bad,pure,Except.pure]
      simpa using List.any_eq_false.mp bad
    · simp [Represented,typeDependencies,bind,Except.bind,h,own,bad,pure,Except.pure,throw,throwThe]
      simpa using List.any_eq_true.mp bad
  · cases bound : r.hostBinding.isSome <;> simp [Represented,typeDependencies,bind,Except.bind,h,own,bound,pure,Except.pure,throw,throwThe]

set_option maxHeartbeats 500000 in
theorem child (ok : typeDependencies p t = .ok ts) : u ∈ ts ↔ Child p.records t u := by
  cases t <;> try solve
    | simp [typeDependencies,Ty.inner?,pure,Except.pure,throw,throwThe] at ok <;> subst ts <;> simp [Child]
  rename_i n args
  cases h : p.records.find? (·.name == n)
  · simp [typeDependencies,h,throw,throwThe] at ok
  rename_i r
  cases own : r.isHostOwned
  · cases bad : (r.fieldsAt args).any (fun f => f.ty.embedsHostOwned p.records)
    · simp [typeDependencies,bind,Except.bind,h,own,bad,pure,Except.pure] at ok
      subst ts
      simp [Child,h,own,List.mem_map,List.mem_flatMap,List.mem_filterMap]
    · simp [typeDependencies,bind,Except.bind,h,own,bad,pure,Except.pure,throw,throwThe] at ok
  · cases bound : r.hostBinding.isSome
    · simp [typeDependencies,bind,Except.bind,h,own,bound,throw,throwThe] at ok
    · simp [typeDependencies,bind,Except.bind,h,own,bound,pure,Except.pure] at ok
      subst ts
      simp [Child,h,own]

theorem resolved_iff : Resolved p roots ↔ ∃ ts, roots ⊆ ts ∧
    ∀ t ∈ ts, Represented p.records t ∧ ∀ u, Child p.records t u → u ∈ ts := by
  constructor
  · rintro ⟨ts,base,represented_⟩
    refine ⟨ts,base,fun t m => ?_⟩
    obtain ⟨cs,ok,inside⟩ := represented_ t m
    exact ⟨represented.mp ⟨_,ok⟩,fun _ use_ => inside ((child ok).mpr use_)⟩
  · rintro ⟨ts,base,decl⟩
    refine ⟨ts,base,fun t m => ?_⟩
    obtain ⟨rep,inside⟩ := decl t m
    obtain ⟨cs,ok⟩ := represented.mpr rep
    exact ⟨cs,ok,fun _ use_ => inside _ ((child ok).mp use_)⟩

inductive Required (rs : List Record) (roots : List Ty) : Ty → Prop where
  | root (h : t ∈ roots) : Required rs roots t
  | child (base : Required rs roots t) (slot : Child rs t u) : Required rs roots u

theorem Inventory.required (v : Inventory p roots ts) : t ∈ ts ↔ Required p.records roots t := by
  constructor
  · intro h
    have path := (v.needed t).mp h
    clear h
    induction path with
    | root used => exact .root used
    | step _ ok used ih => exact .child ih ((child ok).mp used)
  · intro path
    induction path with
    | root used => exact (v.needed _).mpr (.root used)
    | child _ pick ih =>
      obtain ⟨_,ok,has_⟩ := v.closed _ ih
      exact has_ ((child ok).mpr pick)

end Vive.Core.Native.Layout
