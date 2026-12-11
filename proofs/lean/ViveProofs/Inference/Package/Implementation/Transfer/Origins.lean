-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Terms
import ViveProofs.Inference.Package.Implementation.Labels
import ViveProofs.Effects.Link.Distinct

/-! The serialized parent map uses the parameter's source
    label as its key. Distinct labels make each recorded loan
    and each omitted origin unambiguous on reload. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open ViveProofs.Json (field?)

def distinct (ps : Array ParamDecl) := (labels ps).toList.Nodup

def origins (ps : Array ParamDecl) := if (originFields ps).isEmpty then none else some (Lean.Json.mkObj (originFields ps))

private theorem field_mem (unique : distinct ps) (hit : p ∈ ps) :
    (p.name.text,v) ∈ originFields ps ↔ p.origin.map (fun q => Lean.Json.str q.text) = some v := by
  have all_ : (ps.toList.map (fun p => p.name.text)).Nodup := by simpa [distinct,labels] using unique
  unfold originFields
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨src,mem,field_⟩
    obtain ⟨label,loc,eq⟩ := Option.map_eq_some.mp field_
    obtain ⟨name,rfl⟩ := Prod.mk.inj eq
    have same := Effects.Link.unique_key _ _ all_ mem (Array.mem_toList.mpr hit) name
    subst src
    rw [loc]
    rfl
  · intro found
    obtain ⟨q,loc,rfl⟩ := Option.map_eq_some.mp found
    exact ⟨p,Array.mem_toList.mpr hit,by rw [loc]; rfl⟩

private theorem get (unique : distinct ps) (hit : p ∈ ps) :
    field? (Lean.Json.mkObj (originFields ps)) p.name.text = p.origin.map (fun q => Lean.Json.str q.text) := by
  apply Option.ext
  intro v
  change _ = some v ↔ _ = some v
  rw [←field_mem unique hit]
  refine ⟨Json.member_of_get,fun m => Json.get_value m ?_⟩
  intro other h
  exact Option.some.inj (((field_mem unique hit).mp h).symm.trans ((field_mem unique hit).mp m))

private theorem read (unique : distinct ps) (hit : p ∈ ps) :
    ((Lean.Json.mkObj (originFields ps)).getObjValAs? String p.name.text).toOption = p.origin.map Token.text := by
  change (Lean.Json.getStr? ((field? _ _).getD .null)).toOption = _
  rw [get unique hit]
  cases p.origin <;> rfl

theorem origin_at (loaded : field? j "origins" = origins ps) (unique : distinct ps) (hit : p ∈ ps) :
    parent j p.name.text = p.origin.map Token.text := by
  change (field? j "origins").bind _ = _
  rw [loaded]
  unfold origins
  split
  · rename_i empty_
    have empty' : originFields ps = [] := by simpa using empty_
    have no := read unique hit
    rw [empty'] at no
    exact no
  · exact read unique hit

end ViveProofs.Inference.Package.Implementation.Transfer
