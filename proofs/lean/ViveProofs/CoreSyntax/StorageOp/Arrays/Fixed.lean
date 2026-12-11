-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Arrays
import ViveProofs.CoreSyntax.StorageOp.Arrays.Sequence
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! The array source may be owned or referenced. Filling and
    exchanging an item require the owned array descriptor. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveArrayOp)
open SystemOp (typed_iff word_iff)
open Header (bind_iff)

private theorem array (t : Ty) (err : String) (next : Nat → Ty → Result Op) :
    (match t with | .array n elem => next n elem | _ => .error err) = .ok op ↔
      ∃ n elem, t = Ty.array n elem ∧ next n elem = .ok op := by
  cases t <;> simp [and_assoc]

theorem fill_iff : resolveArrayOp p s ["array.fill",a,b] = .ok op ↔ Fill p.records s a b op := by
  constructor
  · intro h
    obtain ⟨i,d,more⟩ := bind_iff.mp h
    obtain ⟨n,t,ty,more⟩ := (array (s.slot i).ty _ _).mp more
    obtain ⟨_,dup,more⟩ := bind_iff.mp more
    obtain ⟨j,v,eq⟩ := bind_iff.mp more
    exact ⟨i,n,t,⟨d,ty⟩,admits_iff.mp dup,j,typed_iff.mp v,Except.ok.inj eq⟩
  · rintro ⟨i,n,t,⟨d,ty⟩,dup,j,v,rfl⟩
    refine bind_iff.mpr ⟨i,d,?_⟩
    rw [ty]
    exact bind_iff.mpr ⟨(),admits_iff.mpr dup,bind_iff.mpr ⟨j,typed_iff.mpr v,rfl⟩⟩

theorem get_iff : resolveArrayOp p s ["array.get",a,b,idx] = .ok op ↔ Get s a b idx op := by
  constructor
  · intro h
    obtain ⟨j,v,more⟩ := bind_iff.mp h
    obtain ⟨n,t,ty,more⟩ := (array (s.slot j).ty.referent _ _).mp more
    obtain ⟨i,d,more⟩ := bind_iff.mp more
    obtain ⟨x,pos,eq⟩ := bind_iff.mp more
    exact ⟨j,n,t,⟨v,ty⟩,i,x,ref_iff.mp d,word_iff.mp pos,Except.ok.inj eq⟩
  · rintro ⟨j,n,t,⟨v,ty⟩,i,x,d,pos,rfl⟩
    refine bind_iff.mpr ⟨j,v,?_⟩
    rw [ty]
    exact bind_iff.mpr ⟨i,ref_iff.mpr d,bind_iff.mpr ⟨x,word_iff.mpr pos,rfl⟩⟩

theorem exchange_iff : resolveArrayOp p s ["array.exchange",a,idx,b] = .ok op ↔ Exchange s a idx b op := by
  constructor
  · intro h
    obtain ⟨i,d,more⟩ := bind_iff.mp h
    obtain ⟨n,t,ty,more⟩ := (array (s.slot i).ty _ _).mp more
    obtain ⟨x,pos,more⟩ := bind_iff.mp more
    obtain ⟨j,v,eq⟩ := bind_iff.mp more
    exact ⟨i,n,t,⟨d,ty⟩,x,j,word_iff.mp pos,typed_iff.mp v,Except.ok.inj eq⟩
  · rintro ⟨i,n,t,⟨d,ty⟩,x,j,pos,v,rfl⟩
    refine bind_iff.mpr ⟨i,d,?_⟩
    rw [ty]
    exact bind_iff.mpr ⟨x,word_iff.mpr pos,bind_iff.mpr ⟨j,typed_iff.mpr v,rfl⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Arrays
