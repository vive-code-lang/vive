-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Fields
import ViveProofs.Inference.Package.Nominal.Loading

/-! Decoding the producer's logical interface preserves all
    owner bindings and precisely the reachable local type rows. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Std (HashMap)
open Vive.Core.Result (bind_ok)

theorem bindings {m : Interface} (load : Interface.fromApi m.api = .ok out) (q : String) :
    out.typeBindings[q]? = m.typeBindings[q]? := by
  have read := (tables load).bindings
  have eq := (fields m).owners
  by_cases empty : m.typeBindings.isEmpty
  · simp [saved,empty] at eq
    rw [absent read eq,HashMap.getElem?_empty]
    symm
    simpa using HashMap.not_mem_of_isEmpty (a := q) empty
  · simp [saved,empty] at eq
    exact name_table read eq q

theorem owners {m : Interface} (load : Interface.fromApi (m.publish s) = .ok out) (q v : String) :
    out.typeBindings[q]? = some v ↔ Used m q ∧ (s.binding? m q).toOption.map Interface.origin = some v := by
  rw [publish] at load
  rw [bindings load,pinned]

theorem loaded_types {m : Interface} (load : Interface.fromApi m.api = .ok out) :
    readTable m.api "types" (readDecl (visibility m)) = .ok out.types := by
  obtain ⟨_,names,entries⟩ := (tables load).types
  rw [public_labels] at names
  cases Except.ok.inj names
  exact entries

theorem raw_type {m : Interface} (load : Interface.fromApi m.api = .ok out) (n : String) (g : Decl) :
    out.types[n]? = some g ↔ Needs m n ∧ ∃ d, m.types[n]? = some d ∧
      readDecl (visibility m) n (typeDeclJson d) = .ok g := by
  rw [project (loaded_types load) (fields m).definitions (Json.object _)]
  simp only [definition_iff]
  constructor
  · rintro ⟨_,⟨need,d,found,rfl⟩,read⟩
    exact ⟨need,d,found,read⟩
  · rintro ⟨need,d,found,read⟩
    exact ⟨_,⟨need,d,found,rfl⟩,read⟩

theorem acquired {m : Interface} (load : Interface.fromApi m.api = .ok out) (need : Needs m n)
    (found : m.types[n]? = some d) :
    ∃ g, out.types[n]? = some g ∧ readDecl (visibility m) n (typeDeclJson d) = .ok g := by
  have eq := projection (loaded_types load) (fields m).definitions (Json.object _) n
  rw [(definition_iff ..).mpr ⟨need,d,found,rfl⟩] at eq
  cases h : out.types[n]? <;> simp [h] at eq
  exact ⟨_,rfl,eq.symm⟩

theorem exists_iff {m : Interface} (load : Interface.fromApi m.api = .ok out) (n : String) :
    n ∈ out.types ↔ Needs m n ∧ n ∈ m.types := by
  simp only [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists]
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨need,d,hit,_⟩ := (raw_type load n g).mp h
    exact ⟨need,d,hit⟩
  · rintro ⟨need,d,hit⟩
    obtain ⟨g,has,_⟩ := acquired load need hit
    exact ⟨g,has⟩

theorem contains {m : Interface} (load : Interface.fromApi m.api = .ok out) (need : Needs m n) :
    out.types.contains n = m.types.contains n := by
  apply Bool.eq_iff_iff.mpr
  simpa [←HashMap.mem_iff_contains,need] using exists_iff load n

end ViveProofs.Inference.Package.Nominal
