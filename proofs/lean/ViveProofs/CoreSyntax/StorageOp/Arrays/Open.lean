-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Arrays.Views
import ViveProofs.CoreSyntax.StorageOp.Guards
import Vive.Core.Check.Resolve

/-! A typed opening calculates its interval in parent elements
    when the parent is typed, and in bytes for a byte parent. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveOrdinaryOp)
open SystemOp (word_iff)
open Header (bind_iff)

private theorem parent_iff (parent elem : Ty) (writable : Bool) (next : Result Op) :
    (do
      unless parent.isWindow do throw "view.open requires a byte or typed view source"
      if writable && !parent.isExclusiveView then throw "view.open requires a mutable parent for a mutable child"
      if let .view _ item := parent then
        unless elem == item do throw s!"view.open requires a child of '{item.spelling}'"
      next) = .ok op ↔ Parent parent writable elem ∧ next = .ok op := by
  cases parent <;> cases writable <;>
    simp [Parent,Ty.isWindow,Ty.isByteView,Ty.isTypedView,Ty.isExclusiveView,
      bind,Except.bind,throw,pure,Except.pure]
  all_goals rename_i w t
  all_goals cases w <;> by_cases e : t = elem <;> simp [e,eq_comm]
  all_goals simp [Ne.symm e]

theorem open_iff : resolveOrdinaryOp p s ["view.open",a,b,start,n] = .ok op ↔ Opening p.records s a b start n op := by
  constructor
  · intro ok
    obtain ⟨_,_,more⟩ := bind_iff.mp ok
    split at more <;> try contradiction
    rename_i w elem v
    obtain ⟨j,src,more⟩ := bind_iff.mp more
    obtain ⟨access,more⟩ := (parent_iff (s.slot j).ty elem w _).mp more
    obtain ⟨i,loan,more⟩ := bind_iff.mp more
    obtain ⟨shape,obj,more⟩ := bind_iff.mp more
    obtain ⟨x,first,more⟩ := bind_iff.mp more
    obtain ⟨y,count,eq⟩ := bind_iff.mp more
    exact ⟨i,j,w,elem,shape,loan_iff.mp loan,src,access,ObjectShape.ofType_describes obj,
      x,y,word_iff.mp first,word_iff.mp count,Except.ok.inj eq⟩
  · rintro ⟨i,j,w,t,shape,loan,src,access,obj,x,y,first,count,rfl⟩
    refine bind_iff.mpr ⟨i,loan.1.1,?_⟩
    rw [loan.1.2]
    refine bind_iff.mpr ⟨j,src,(parent_iff (s.slot j).ty t w _).mpr ⟨access,?_⟩⟩
    refine bind_iff.mpr ⟨i,loan_iff.mpr loan,bind_iff.mpr ⟨shape,Reference.ObjectCodec.generated obj,?_⟩⟩
    exact bind_iff.mpr ⟨x,word_iff.mpr first,bind_iff.mpr ⟨y,word_iff.mpr count,rfl⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Arrays
