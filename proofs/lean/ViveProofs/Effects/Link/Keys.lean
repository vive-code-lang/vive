-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Claims

/-! Qualification keeps distinct source claims distinct, even when
    nominal types in the root are qualified and procedures are not. -/
namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Inference.Persistence (Plain)
open Symbols (Simple)

/-- The symbol chosen by the production linker for a declaration. -/
def resolvedName (g : ModuleGraph) (u : UnitSource) (d : Decl) :=
  let ns := Names.collect g
  if ns.qualifiedTypes then ns.canonical u.parsed.name.text d.name.text (isType d.value) else d.name.text

def unitKeys (g : ModuleGraph) (u : UnitSource) := u.parsed.declarations.toList.map (resolvedName g u)

def keys (g : ModuleGraph) := g.modules.toList.flatMap (unitKeys g)

structure DistinctNames (xs : List String) : Prop where
  plain : ∀ n ∈ xs, Plain n
  unique : xs.Nodup

private theorem form (h : Simple d.name.text) :
    resolvedName g u d = u.parsed.name.text ++ "." ++ d.name.text ∨
      (resolvedName g u d = d.name.text ∧ ((Names.collect g).qualifiedTypes → u.parsed.name.text = g.root)) := by
  simp only [resolvedName,Names.canonical,(Symbols.avoids _ _).mpr h.2,Symbols.root,Bool.false_eq_true,↓reduceIte]
  by_cases q : (Names.collect g).qualifiedTypes <;> by_cases root : u.parsed.name.text = g.root <;>
    cases isType d.value <;> simp [q,root]

theorem same_owner (a : u ∈ g.modules) (b : v ∈ g.modules)
    (x : (Names.collect g).qualifiedTypes → u.parsed.name.text = g.root)
    (y : (Names.collect g).qualifiedTypes → v.parsed.name.text = g.root) : u.parsed.name.text = v.parsed.name.text := by
  by_cases q : (Names.collect g).qualifiedTypes
  · exact (x q).trans (y q).symm
  have size : g.modules.size ≤ 1 := Nat.le_of_not_gt fun n => q ((Symbols.qualified _).mpr (.inl n))
  obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem a
  obtain ⟨j,hj,rfl⟩ := Array.getElem_of_mem b
  have : i = j := by omega
  cases this
  rfl

theorem resolved_simple (u_ : u ∈ g.modules) (v_ : v ∈ g.modules) (x : Simple d.name.text) (y : Simple e.name.text)
    (eq : resolvedName g u d = resolvedName g v e) : u.parsed.name.text = v.parsed.name.text ∧ d.name.text = e.name.text := by
  rcases form (g := g) (u := u) x with a|⟨a,ar⟩ <;>
    rcases form (g := g) (u := v) y with b|⟨b,br⟩ <;> rw [a,b] at eq
  · exact Symbols.dotted_inj x.2 y.2 eq
  · exact (y.2 (by rw [←eq]; simp)).elim
  · exact (x.2 (by rw [eq]; simp)).elim
  · exact ⟨same_owner u_ v_ ar br,eq⟩

theorem Identifiers.resolved (ids : Identifiers g) (u_ : u ∈ g.modules) (d_ : d ∈ u.parsed.declarations)
    (v_ : v ∈ g.modules) (e_ : e ∈ v.parsed.declarations) (eq : resolvedName g u d = resolvedName g v e) :
    u.parsed.name.text = v.parsed.name.text ∧ d.name.text = e.name.text :=
  resolved_simple u_ v_ (ids.simple _ u_ _ d_) (ids.simple _ v_ _ e_) eq

theorem simple_clear (p : Plain u.parsed.name.text) (a : Simple d.name.text) : Plain (resolvedName g u d) := by
  rcases form (g := g) (u := u) a with eq|⟨eq,_⟩ <;> rw [eq]
  · simp [Plain]; exact ⟨p,a.1⟩
  · exact a.1

theorem Identifiers.clear (ids : Identifiers g) (hu : u ∈ g.modules) (hd : d ∈ u.parsed.declarations) :
    Plain (resolvedName g u d) :=
  simple_clear (ids.plain _ hu) (ids.simple _ hu _ hd)

def Distinguishes (g : ModuleGraph) :=
  ∀ u ∈ g.modules, ∀ d ∈ u.parsed.declarations, ∀ v ∈ g.modules, ∀ e ∈ v.parsed.declarations,
    resolvedName g u d = resolvedName g v e → u.parsed.name.text = v.parsed.name.text ∧ d.name.text = e.name.text

private theorem local_keys (resolve : Distinguishes g) (hu : u ∈ g.modules) (distinct : (labels u.parsed.declarations).Nodup) : (unitKeys g u).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp distinct)
  intro _ _ a b apart eq
  exact apart (resolve _ hu _ (Array.mem_toList.mp a) _ hu _ (Array.mem_toList.mp b) eq).2

theorem unique_keys (resolve : Distinguishes g) (owners : (ViveProofs.Parser.Capture.names g.modules).Nodup)
    (distinct : ∀ u ∈ g.modules, (labels u.parsed.declarations).Nodup) : (keys g).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ mem => local_keys resolve (Array.mem_toList.mp mem) (distinct _ (Array.mem_toList.mp mem)),?_⟩
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp owners)
  intro _ _ a b apart _ left _ right eq
  obtain ⟨_,d,rfl⟩ := List.mem_map.mp left
  obtain ⟨_,e,rfl⟩ := List.mem_map.mp right
  exact apart (resolve _ (Array.mem_toList.mp a) _ (Array.mem_toList.mp d)
    _ (Array.mem_toList.mp b) _ (Array.mem_toList.mp e) eq).1

theorem Identifiers.keys (ids : Identifiers g) : DistinctNames (keys g) := by
  constructor
  · intro name mem
    obtain ⟨u,member,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,hit,rfl⟩ := List.mem_map.mp here
    exact ids.clear (Array.mem_toList.mp member) (Array.mem_toList.mp hit)
  exact unique_keys (fun _ a _ b _ c _ d => ids.resolved a b c d) ids.modules ids.distinct

end ViveProofs.Effects.Link
