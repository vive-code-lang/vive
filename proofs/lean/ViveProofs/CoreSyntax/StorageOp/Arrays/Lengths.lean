-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Arrays
import ViveProofs.CoreSyntax.StorageOp.Arrays.Sequence
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! The length of an indexed sequence is read from its
    descriptor into a word slot. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveArrayOp)
open SystemOp (typed_iff)
open Header (bind_iff)

private theorem arrayType (ty : Ty) : (ty matches .array ..) ↔ ∃ n t, ty = Ty.array n t := by cases ty <;> simp

theorem array_length_iff : resolveArrayOp p s ["array.len",a,b] = .ok op ↔ ArrayLength s a b op := by
  constructor
  · intro h
    obtain ⟨j,src,more⟩ := bind_iff.mp h
    simp only [pure_bind,refused_bind,require] at more
    obtain ⟨n,t,ty⟩ := (arrayType _).mp more.1
    obtain ⟨i,dst,eq⟩ := bind_iff.mp more.2
    exact ⟨j,n,t,⟨src,ty⟩,i,typed_iff.mp dst,Except.ok.inj eq⟩
  · rintro ⟨j,n,t,⟨src,ty⟩,i,dst,rfl⟩
    refine bind_iff.mpr ⟨j,src,?_⟩
    simp [ty,typed_iff.mpr dst,bind,Except.bind,pure,Except.pure]

private theorem sliceType (ty : Ty) : (ty matches .slice _) ↔ ∃ t, ty = Ty.slice t := by cases ty <;> simp

theorem slice_length_iff : resolveArrayOp p s ["slice.len",a,b] = .ok op ↔ SliceLength s a b op := by
  constructor
  · intro h
    obtain ⟨j,src,more⟩ := bind_iff.mp h
    simp only [pure_bind,refused_bind,require] at more
    obtain ⟨t,ty⟩ := (sliceType _).mp more.1
    obtain ⟨i,dst,eq⟩ := bind_iff.mp more.2
    exact ⟨j,i,⟨t,src,ty⟩,typed_iff.mp dst,Except.ok.inj eq⟩
  · rintro ⟨j,i,⟨t,src,ty⟩,dst,rfl⟩
    refine bind_iff.mpr ⟨j,src,?_⟩
    simp [ty,typed_iff.mpr dst,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Arrays
