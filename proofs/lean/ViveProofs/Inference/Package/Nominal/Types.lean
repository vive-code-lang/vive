-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Logical
import ViveProofs.Inference.Package.Nominal.Shape

/-! Each retained declaration reloads at its original key
    with the same visibility, nominal structure and child names. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Vive.Core.Result (bind_ok)

private theorem read {m : Interface} {n : String} (found : m.types[n]? = some d)
    (ok : readDecl (visibility m) n (typeDeclJson d) = .ok g) :
    nominal d.value ∧ g = replica n d := by
  unfold readDecl at ok
  obtain ⟨_,value,ok⟩ := bind_ok ok
  obtain ⟨data,rfl⟩ := (shape_iff d).mp value
  cases ok
  rw [visible found]
  exact ⟨data,rfl⟩

theorem stored {m : Interface} (load : Interface.fromApi m.api = .ok out) (need : Needs m n)
    (found : m.types[n]? = some d) : nominal d.value ∧ out.types[n]? = some (replica n d) := by
  obtain ⟨_,hit,copy⟩ := acquired load need found
  obtain ⟨data,rfl⟩ := read found copy
  exact ⟨data,hit⟩

theorem type_iff {m : Interface} (load : Interface.fromApi m.api = .ok out) (n : String) (g : Decl) :
    out.types[n]? = some g ↔ ∃ d, m.types[n]? = some d ∧ Needs m n ∧ g = replica n d := by
  constructor
  · intro h
    obtain ⟨need,d,found,copy⟩ := (raw_type load n g).mp h
    exact ⟨d,found,need,(read found copy).2⟩
  · rintro ⟨_,found,need,rfl⟩
    exact (stored load need found).2

/-- The public entry observed by any consumer is precisely the
    original public declaration with archive token positions. -/
theorem public_iff {m : Interface} (load : Interface.fromApi m.api = .ok out) (n : String) (g : Decl) :
    out.types[n]? = some g ∧ g.isPublic ↔ ∃ d, m.types[n]? = some d ∧ d.isPublic ∧ g = replica n d := by
  constructor
  · rintro ⟨has,pub⟩
    obtain ⟨_,found,_,rfl⟩ := (type_iff load n g).mp has
    exact ⟨_,found,pub,rfl⟩
  · rintro ⟨_,found,pub,rfl⟩
    exact ⟨(stored load (needs_public found pub) found).2,pub⟩

theorem closed {m : Interface} (load : Interface.fromApi m.api = .ok out) {n : String}
    (restored : out.types[n]? = some g) (edge : k ∈ declChildren g) :
    Needs m k ∧ out.types[k]? = m.types[k]?.map (replica k) := by
  obtain ⟨_,found,need,rfl⟩ := (type_iff load n g).mp restored
  rw [children_replica] at edge
  have next := Reachable.child need found edge
  refine ⟨next,?_⟩
  apply Option.ext
  intro d
  change _ = some d ↔ _ = some d
  rw [type_iff load]
  have child : Needs m k := next
  simp only [child,true_and,Option.map_eq_some',eq_comm (a := d)]

end ViveProofs.Inference.Package.Nominal
