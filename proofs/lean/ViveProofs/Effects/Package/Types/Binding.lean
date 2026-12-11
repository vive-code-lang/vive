-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Reexports
import ViveProofs.Effects.Package.Scope
import ViveProofs.Text.Join

/-! Reexported nominal references select a module by its stable
    origin. Qualified spellings preserve their source components. -/
namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Std (HashMap)

inductive Binding (s : Scope) (m : Interface) (q : String) (target : Interface) : Prop where
  | exact (known : s.modules[q]? = some target)
  | saved (ordinary : s.modules[q]? = none) (bound : m.typeBindings[q]? = some k) (lookup : s.modules[k]? = some target)
  | lexical (ordinary : s.modules[q]? = none) (free : m.typeBindings[q]? = none)
      (owner : Locates s (m.imports.getD q q) target)

theorem binding_iff (coh : Coherent s) : s.binding? m q = .ok target ↔ Binding s m q target := by
  constructor
  · intro h
    unfold Scope.binding? at h
    cases own : s.modules[q]? <;> simp only [own,pure_bind] at h
    · cases slot : m.typeBindings[q]? <;> simp only [slot,pure_bind] at h
      · exact .lexical own slot ((module_iff coh).mp h)
      rename_i k
      split at h <;> try contradiction
      cases h
      exact .saved own slot (by assumption)
    cases h
    exact .exact own
  · intro r
    cases r with
    | exact seen => simp [Scope.binding?,seen]; rfl
    | saved absent hit target_ => simp [Scope.binding?,absent,hit,target_]; rfl
    | lexical absent free loc => simp only [Scope.binding?,absent,free,pure_bind]; exact (module_iff coh).mpr loc

theorem Binding.known (v : Binding s m q target) (coh : Coherent s) : Known s target := by
  cases v with
  | exact has | saved _ _ has => rw [coh.origin _ _ has] at has; exact has
  | lexical _ _ loc => exact loc.2

theorem exact_origin (known : Known s m) : s.binding? here m.origin = .ok m := by
  simp only [Scope.binding?,show s.modules[m.origin]? = some m from known]
  rfl

theorem retained_owner (coh : Coherent s) (known : Known s owner) :
    s.binding? here (reexportQualifier s here owner) = .ok owner := by
  unfold reexportQualifier
  cases probe : s.binding? here owner.qualifiedName with
  | error => exact exact_origin known
  | ok m =>
    have present := ((binding_iff coh).mp probe).known coh
    by_cases same : m.origin = owner.origin
    · unfold Known at present
      rw [same,known] at present
      cases Option.some.inj present
      simpa [Except.toOption] using probe
    · simpa [Except.toOption,same] using exact_origin (here := here) known

theorem qualifier_eq {s : Scope} {here owner : Interface} :
    reexportQualifier s here owner = if (s.binding? here owner.qualifiedName).toOption.map Interface.origin = some owner.origin
      then owner.qualifiedName else owner.origin := by
  unfold reexportQualifier
  cases probe : s.binding? here owner.qualifiedName <;> simp [Except.toOption]

theorem joined (clean : '.' ∉ label.toList) : qualified (q ++ "." ++ label) = some (q,label) := by
  have parts := Text.split_last q '.' clean
  have eq := Text.split_join q '.'
  have ne := ((Text.splitOn_iff q '.').mp rfl).nonempty
  change (q ++ "." ++ label).splitOn "." = q.splitOn "." ++ [label] at parts
  change String.intercalate "." (q.splitOn ".") = q at eq
  change q.splitOn "." ≠ [] at ne
  have last (xs : List String) : (xs ++ [label]).getLast! = label := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      change ((x :: xs) ++ [label]).getLast _ = label
      rw [List.getLast_append]
      simp
  simp only [qualified,parts,List.dropLast_concat,last,eq]
  cases list : q.splitOn "." with
  | nil => contradiction
  | cons head tail => cases tail <;> rfl

end ViveProofs.Effects.Package
