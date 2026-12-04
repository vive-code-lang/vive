-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Selection

/-! Across two package registries, a type used by the exported
    contract keeps its original nominal key or intrinsic role. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
open Inference.Package.Nominal (Needs)
open Types (primitive)
open Vive.Core.Result (bind_ok)

theorem Slot.identity (p : Supplier s m dst) (slot : Slot dst k d g) : nominal dst g = nominal m d := by
  simp [nominal,p.address.1,p.address.2,slot.name]

theorem Ready.named (h : Ready s t m recv) (simple : Flat m) (need : Needs m raw) (ok : s.named m mode raw = .ok ty) :
    t.named recv mode raw = .ok ty := by
  rcases named_iff.mp ok with prim | ⟨no,owner,d,found,rfl⟩
  · obtain ⟨_,_,kind,role⟩ := primitive_iff.mp prim
    obtain ⟨_,val⟩ := h.intrinsic need kind
    exact named_iff.mpr (.inl (primitive_iff.mpr ⟨_,_,val,role⟩))
  apply named_iff.mpr
  right
  cases path : qualified raw with
  | none =>
    obtain ⟨rfl,hit⟩ := (local_type path).mp found
    have provider := Supplier.archive h.capture
    obtain ⟨g,slot⟩ := provider.needed (h.keys m h.known) need hit
    refine ⟨?_,recv,g,(local_type path).mpr ⟨rfl,slot.read⟩,slot.identity provider⟩
    rw [primitive_local path,slot.builtin hit,←primitive_local (s := s) path,no]
  | some pair =>
    obtain ⟨q,k⟩ := pair
    obtain ⟨old,hit,pub⟩ := (remote_type path simple).mp found
    obtain ⟨v,provided⟩ := h.bind ⟨raw,k,need,path⟩ old
    obtain ⟨g,slot⟩ := provided.supplier.published provided.types hit pub
    refine ⟨?_,v,g,selected path provided.selected slot.read (slot.public.trans pub),slot.identity provided.supplier⟩
    rw [primitive_remote path provided.selected,←provided.key,slot.builtin hit,←primitive_remote path old,no]

def UsedType (m : Interface) (ref : TypeRef) := ∀ n ∈ typeChildren ref, Needs m n

theorem Ready.resolve (h : Ready s t m recv) (simple : Flat m) (used : UsedType m ref)
    (ok : s.resolveTy m ref mode = .ok ty) : t.resolveTy recv ref mode = .ok ty := by
  cases ref with
  | host => exact ok
  | named n => exact h.named simple (used _ (by simp [typeChildren])) ok
  | result a b =>
    unfold Scope.resolveTy at ok
    obtain ⟨_,first,ok⟩ := bind_ok ok
    obtain ⟨_,second,ok⟩ := bind_ok ok
    have ua := used a.text (by simp [typeChildren])
    have ub := used b.text (by simp [typeChildren])
    simpa only [Scope.resolveTy,h.named simple ua first,h.named simple ub second,Bind.bind,Except.bind] using ok

end ViveProofs.Effects.Package.Consumer
