-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Bytes
import ViveProofs.CoreSyntax.StorageOp.Bytes.Series

/-! Read the two descriptor constructors with their lifetime
    and access requirements and the original word arguments. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes
open Vive.Core
open Check (resolveByteOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

theorem window_iff : resolveByteOp s ("bytes.window"::dst::src::start::count::args) = .ok op ↔
    Window s dst src start count args op := by
  constructor
  · intro h
    obtain ⟨i,d,rest⟩ := bind_iff.mp h
    obtain ⟨j,v,rest⟩ := bind_iff.mp rest
    have target := (view_iff ..).mp d
    have parent := (view_iff ..).mp v
    simp only [pure_bind,refused_bind,forbid,require] at rest
    exact ⟨i,j,target,parent,(permission_iff target parent).mp ⟨rest.1,rest.2.1⟩,
      (arguments_iff ..).mp rest.2.2⟩
  · rintro ⟨i,j,d,v,permit,a⟩
    refine bind_iff.mpr ⟨i,(view_iff ..).mpr d,bind_iff.mpr ⟨j,(view_iff ..).mpr v,?_⟩⟩
    simp only [pure_bind,refused_bind,forbid,require]
    obtain ⟨pos,access_⟩ := (permission_iff d v).mpr permit
    exact ⟨pos,access_,(arguments_iff ..).mpr a⟩

theorem span_iff : resolveByteOp s ["span.open",dst,src,start,count] = .ok op ↔ Span s dst src start count op := by
  constructor
  · intro h
    obtain ⟨i,d,rest⟩ := bind_iff.mp h
    obtain ⟨j,v,rest⟩ := bind_iff.mp rest
    simp only [pure_bind,refused_bind,forbid,require,List.contains_iff_mem,Nat.not_lt] at rest
    obtain ⟨x,a,rest_⟩ := bind_iff.mp rest.2.2
    obtain ⟨y,b,eq⟩ := bind_iff.mp rest_
    exact ⟨i,j,typed_iff.mp d,⟨v,rest.2.1⟩,rest.1,x,y,word_iff.mp a,word_iff.mp b,Except.ok.inj eq⟩
  · rintro ⟨i,j,d,⟨v,ty⟩,loc,x,y,a,b,rfl⟩
    refine bind_iff.mpr ⟨i,typed_iff.mpr d,bind_iff.mpr ⟨j,v,?_⟩⟩
    simp only [pure_bind,refused_bind,forbid,require,List.contains_iff_mem,Nat.not_lt]
    exact ⟨loc,ty,bind_iff.mpr ⟨x,word_iff.mpr a,bind_iff.mpr ⟨y,word_iff.mpr b,rfl⟩⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Bytes
