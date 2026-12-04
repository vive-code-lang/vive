-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Object.Selection

/-! Recover the nominal and physical paths from a successful
    projection. Byte selections use the actual octet layout. -/
namespace ViveProofs.CoreSyntax.StorageOp.Object
open Vive.Core
open Vive.Core.Reference
open ObjectShape (selectWindow describes ofType_describes)

private theorem byte_layout (h : selectWindow rs t none labels = .ok p) :
    ∃ elem, describes rs elem .octet ∧ elem.layout = p.layout := by
  unfold selectWindow at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Result.bind_ok h
  simp only [Option.isNone,Option.getD,↓reduceIte] at h
  split at h <;> try contradiction
  simp only [pure_bind] at h
  obtain ⟨s,ok,h⟩ := Result.bind_ok h
  split at h <;> cases h
  exact ⟨s,ofType_describes ok,rfl⟩

theorem derive (h : selectWindow rs t goal labels = .ok p) : Selection rs t goal labels p := by
  have fit := ObjectShape.selectWindow_within h
  cases goal with
  | none =>
    obtain ⟨eq,shape,ids,leaf,src,_,names,pos,plain,count,_⟩ := ObjectCodec.byteResolved h
    obtain ⟨out,made,geom⟩ := byte_layout h
    subst labels
    exact ⟨rfl,fit,ofType_describes src,ids,leaf,shape,out,names,pos,made,geom,plain,count⟩
  | some to_ =>
    obtain ⟨eq,out,route,r⟩ := ObjectCodec.resolved h
    subst labels
    refine ⟨rfl,fit,ofType_describes r.source,_,_,_,out,r.names,r.position,ofType_describes r.destination,r.layout,?_⟩
    cases flag : route.array with
    | false => exact .inl ⟨by simp [ObjectCodec.Route.target,flag],r.count flag⟩
    | true => exact .inr (by simp [ObjectCodec.Route.target,flag])

end ViveProofs.CoreSyntax.StorageOp.Object
