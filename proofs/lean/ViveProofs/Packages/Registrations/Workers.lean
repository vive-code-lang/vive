-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Names

/-! Shared workers have one signature and summary. Their supplied bodies agree after normalization. -/
namespace ViveProofs.Packages.Registrations
open Vive Vive.Core Vive.Compiler.Package

private theorem equal_member {xs : List Member} (nd : (xs.map (·.signature.name)).Nodup)
    (left : a ∈ xs) (right : b ∈ xs) (key : a.signature.name = b.signature.name) :
    a = b := by
  obtain ⟨i,hi,ai⟩ := List.getElem_of_mem left
  obtain ⟨j,hj,bj⟩ := List.getElem_of_mem right
  have same : i = j := by
    apply List.getElem?_inj (by simpa using hi) nd
    simp [List.getElem?_map,hi,hj,ai,bj,key]
  subst j
  exact ai.symm.trans bj

def policyFlag (m : Member) := m.signature.isMethod || m.signature.policyDefault

def sharedPolicies (xs : List Member) : Std.HashSet String :=
  .ofList (xs.filterMap fun m => if policyFlag m then some m.signature.name else none)

theorem shared_flag {xs : List Member} (nd : (xs.map (·.signature.name)).Nodup)
    (row : m ∈ xs) :
    (sharedPolicies xs).contains m.signature.name = policyFlag m := by
  apply Bool.eq_iff_iff.mpr
  simp only [sharedPolicies,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap]
  constructor
  · rintro ⟨v,mem,found⟩
    split at found
    · rename_i policy
      rw [equal_member nd mem row (Option.some.inj found)] at policy
      exact policy
    · contradiction
  · intro policy
    exact ⟨m,row,by simp [policy]⟩

theorem coalesced_policy (done : coalesce units = .ok combined)
    (row : m ∈ units.flatMap (·.members)) :
    (sharedPolicies combined.members).contains m.signature.name = policyFlag m := by
  obtain ⟨v,mem,eq⟩ := (coalesce_names done).agreed _ row
  have key := congrArg Proc.name eq
  have flag := congrArg (fun (p : Proc) => p.isMethod || p.policyDefault) eq
  change v.signature.name = m.signature.name at key
  change policyFlag v = policyFlag m at flag
  have unique := coalesce_names done
  rw [←key,←flag]
  exact shared_flag (unique.headers.symm ▸ unique.distinct) mem

private theorem shared_worker (done : coalesce units = .ok combined)
    (left : a ∈ units.flatMap (·.members)) (right : b ∈ units.flatMap (·.members))
    (same : a.signature.name = b.signature.name) :
    ∃ v : Member, v.Retains a ∧ v.Retains b := by
  have names := coalesce_names done
  obtain ⟨u,hu,pu⟩ := names.copies _ left
  obtain ⟨v,hv,pv⟩ := names.copies _ right
  have first := congrArg Proc.name (Prod.mk.inj pu.shared).1
  have last := congrArg Proc.name (Prod.mk.inj pv.shared).1
  change u.signature.name = a.signature.name at first
  change v.signature.name = b.signature.name at last
  have eq := equal_member (names.headers.symm ▸ names.distinct)
    hu hv (first.trans (same.trans last.symm))
  subst v
  exact ⟨u,pu,pv⟩

theorem coalesced_facts (done : coalesce units = .ok combined)
    (left : a ∈ units.flatMap (·.members)) (right : b ∈ units.flatMap (·.members))
    (same : a.signature.name = b.signature.name) :
    Normalized.procedure a.signature = Normalized.procedure b.signature ∧ a.effects = b.effects := by
  obtain ⟨_,pu,pv⟩ := shared_worker done left right same
  exact Prod.mk.inj (pu.shared.symm.trans pv.shared)

/-- Includes bodies contributed on different paths through an opaque worker. -/
theorem coalesced_bodies (done : coalesce units = .ok combined)
    (left : a ∈ units.flatMap (·.members)) (right : b ∈ units.flatMap (·.members))
    (same : a.signature.name = b.signature.name) (x : a.body = some p) (y : b.body = some q) :
    Normalized.body p = Normalized.body q := by
  obtain ⟨_,pu,pv⟩ := shared_worker done left right same
  have first := pu.defined (Normalized.body p) (by rw [x]; rfl)
  have last := pv.defined (Normalized.body q) (by rw [y]; rfl)
  exact Option.some.inj (first.symm.trans last)

theorem coalesced_copies (done : coalesce units = .ok combined)
    (left : a ∈ units.flatMap (·.members)) (right : b ∈ units.flatMap (·.members))
    (same : a.signature.name = b.signature.name) :
    Normalized.procedure a.signature = Normalized.procedure b.signature :=
  (coalesced_facts done left right same).1

/-- A repeated declaration of an authorized generic cannot evade the
    registrar check by claiming no type parameters in another supplier. -/
theorem coalesced_holders (done : coalesce units = .ok combined)
    (left : a ∈ units.flatMap (·.members)) (generic : a.signature.params ≠ [])
    (input : u ∈ units) (right : b ∈ u.members) (same : b.signature.name = a.signature.name) :
    (a.signature.name,a.signature.origin,a.signature.sourceName) ∈
      u.members.filterMap fun m =>
        let d := m.signature
        if d.params.isEmpty then none else some (d.name,d.origin,d.sourceName) := by
  have eq := coalesced_copies done (List.mem_flatMap.mpr ⟨u,input,right⟩) left same
  have params := congrArg Proc.params eq
  have origin := congrArg Proc.origin eq
  have source := congrArg Proc.sourceName eq
  change b.signature.params = a.signature.params at params
  change b.signature.origin = a.signature.origin at origin
  change b.signature.sourceName = a.signature.sourceName at source
  exact List.mem_filterMap.mpr ⟨b,right,by simp [params,generic,same,origin,source]⟩

end ViveProofs.Packages.Registrations
