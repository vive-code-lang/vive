-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Transport.Rows
import ViveProofs.Effects.Package.Transport.Decoded

/-! The private-finalizer document field contains the procedures
    selected by the issuer. Every public member read back from
    either array has its grant and name in that issuer. -/
namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package
open Signatures.Loading (finalizers)
open Json.Carries (append_when insert_when set_when)
open Std (HashMap)

def routines (m : Interface) := m.payload.finalizers.map Member.api

def finalizerField (m : Interface) := if m.payload.finalizers.isEmpty then none else some (Lean.toJson (routines m))

theorem finalizer_field (m : Interface) : Json.field? m.api "privateFinalizers" = finalizerField m := by
  suffices h : Json.Carries "privateFinalizers" (finalizerField m) m.api from h.2
  unfold Interface.api Interface.encode finalizerField routines
  dsimp only [Id.run,Bind.bind,Pure.pure]
  repeat' first | apply insert_when | apply append_when | apply set_when | decide
  refine ⟨Json.object _,?_⟩
  rw [Json.get]
  rfl

theorem finalizer_rows (m : Interface) : finalizers m.api = routines m := by
  have val := finalizer_field m
  unfold finalizerField at val
  unfold finalizers
  by_cases empty : m.payload.finalizers.isEmpty
  · rw [if_pos empty] at val
    have none_ := Array.isEmpty_iff.mp empty
    unfold routines
    rw [none_]
    unfold Json.field? at val
    cases field : m.api.getObjVal? "privateFinalizers" <;> simp [field,Except.toOption] at val
    simp [Lean.Json.getObjValAs?,Lean.Json.getObjValD,field,Except.toOption]
  rw [if_neg empty] at val
  rw [Json.decoded val,Json.documents]
  rfl

private theorem claimed {m : Interface} (mem : f ∈ m.payload.finalizers) (pub : f.public) :
    ∃ k : String, m.members[k]? = some f := by
  obtain ⟨k,_,eq⟩ := Array.mem_map.mp mem
  change m.members[k]! = f at eq
  rw [HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?] at eq
  cases found : m.members[k]? <;> simp only [found,Option.getD_some,Option.getD_none] at eq
  · rw [←eq] at pub; cases pub
  exact ⟨k,eq ▸ found⟩

theorem public_source {m : Interface} (read : Interface.fromApi m.api = .ok out) {k : String}
    (slot : out.members[k]? = some g) (pub : g.public) :
    ∃ (n : String) (f : Member), m.members[n]? = some f ∧ f.public ∧ Agreement f g := by
  obtain ⟨doc,mem,found⟩ := decoded_member read (array m) slot
  rw [finalizer_rows] at mem
  rcases Array.mem_append.mp mem with in_|hidden_
  · obtain ⟨orig,listed,rfl⟩ := Array.mem_map.mp in_
    obtain ⟨k,_,hit,yes⟩ := exported_iff.mp listed
    exact ⟨k,orig,hit,yes,(tagged_member m orig).1.imported (imported found)⟩
  obtain ⟨orig,listed,rfl⟩ := Array.mem_map.mp hidden_
  have transported := member_roundtrip found
  rw [transported.public] at pub
  obtain ⟨k,hit⟩ := claimed listed pub
  exact ⟨k,orig,hit,pub,transported⟩

end ViveProofs.Effects.Package.Transport
