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

private theorem same_owner (a : u ∈ g.modules) (b : v ∈ g.modules)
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

theorem Identifiers.resolved (ids : Identifiers g) (u_ : u ∈ g.modules) (d_ : d ∈ u.parsed.declarations)
    (v_ : v ∈ g.modules) (e_ : e ∈ v.parsed.declarations) (eq : resolvedName g u d = resolvedName g v e) :
    u.parsed.name.text = v.parsed.name.text ∧ d.name.text = e.name.text := by
  have x := ids.simple _ u_ _ d_
  have y := ids.simple _ v_ _ e_
  rcases form (g := g) (u := u) x with a|⟨a,ar⟩ <;>
    rcases form (g := g) (u := v) y with b|⟨b,br⟩ <;> rw [a,b] at eq
  · exact Symbols.dotted_inj x.2 y.2 eq
  · exact (y.2 (by rw [←eq]; simp)).elim
  · exact (x.2 (by rw [eq]; simp)).elim
  · exact ⟨same_owner u_ v_ ar br,eq⟩

theorem Identifiers.clear (ids : Identifiers g) (hu : u ∈ g.modules) (hd : d ∈ u.parsed.declarations) :
    Plain (resolvedName g u d) := by
  have a := ids.simple _ hu _ hd
  rcases form (g := g) (u := u) a with eq|⟨eq,_⟩ <;> rw [eq]
  · simp [Plain]; exact ⟨ids.plain _ hu,a.1⟩
  · exact a.1

private theorem local_keys (ids : Identifiers g) (hu : u ∈ g.modules) : (unitKeys g u).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (ids.distinct _ hu))
  intro _ _ a b apart eq
  exact apart (ids.resolved hu (Array.mem_toList.mp a) hu (Array.mem_toList.mp b) eq).2

theorem Identifiers.keys (ids : Identifiers g) : DistinctNames (keys g) := by
  constructor
  · intro name mem
    obtain ⟨u,member,here⟩ := List.mem_flatMap.mp mem
    obtain ⟨d,hit,rfl⟩ := List.mem_map.mp here
    exact ids.clear (Array.mem_toList.mp member) (Array.mem_toList.mp hit)
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ mem => local_keys ids (Array.mem_toList.mp mem),?_⟩
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp ids.modules)
  intro _ _ a b apart _ left _ right eq
  obtain ⟨_,d,rfl⟩ := List.mem_map.mp left
  obtain ⟨_,e,rfl⟩ := List.mem_map.mp right
  exact apart (ids.resolved (Array.mem_toList.mp a) (Array.mem_toList.mp d)
    (Array.mem_toList.mp b) (Array.mem_toList.mp e) eq).1

end ViveProofs.Effects.Link
