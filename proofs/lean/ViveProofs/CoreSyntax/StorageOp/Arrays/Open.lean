-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Arrays.Views
import ViveProofs.CoreSyntax.StorageOp.Guards
import Vive.Core.Check.Resolve

/-! The offset counts units of the parent. The count always refers
    to typed elements, even when the child is a byte window. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveOrdinaryOp)
open SystemOp (word_iff)
open Header (bind_iff)

private theorem windows (ok : Ty.isWindow t) :
    t = .bytes ∨ t = .mutbytes ∨ (∃ w f, t = .packedBytes w f) ∨ ∃ w e, t = .view w e := by
  cases t <;> first | contradiction | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl ⟨_,_,rfl⟩)) | exact .inr (.inr (.inr ⟨_,_,rfl⟩))

private theorem byteKinds (ok : Ty.isByteView t) : t = .bytes ∨ t = .mutbytes ∨ ∃ w f, t = .packedBytes w f := by
  cases t <;> first | contradiction | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨_,_,rfl⟩)

private theorem implies_iff (p q : Bool) : (!p || q) = true ↔ (p → q) := by
  cases p <;> cases q <;> decide

private theorem capture (p : Ty.isWindow src) (q : Ty.isWindow dst)
    (ok : ObjectShape.opening rs src dst = .ok o) : Window rs src dst o := by
  rcases windows p with rfl | rfl | ⟨_,_,rfl⟩ | ⟨w,t,rfl⟩ <;>
    rcases windows q with rfl | rfl | ⟨_,_,rfl⟩ | ⟨v,u,rfl⟩ <;> try contradiction
  all_goals simp only [ObjectShape.opening,ObjectShape.byteLayoutOf,bind_assoc,pure_bind] at ok
  all_goals try
    obtain ⟨_,measured,made⟩ := bind_iff.mp ok
    obtain ⟨shape,item,rfl⟩ := ObjectShape.layoutOf_ok.mp measured
    cases made
    exact .fromBytes rfl (ObjectShape.ofType_describes item)
  all_goals try
    obtain ⟨shape,item,made⟩ := bind_iff.mp ok
    split at made <;> try contradiction
    rename_i plain
    cases made
    exact .toBytes rfl (ObjectShape.ofType_describes item) ((implies_iff ..).mp plain)
  split at ok <;> try contradiction
  rename_i eq
  cases beq_iff_eq.mp eq
  obtain ⟨_,measured,made⟩ := bind_iff.mp ok
  obtain ⟨shape,item,rfl⟩ := ObjectShape.layoutOf_ok.mp measured
  cases made
  exact .same (ObjectShape.ofType_describes item)

private theorem generate (range : Window rs src dst o) :
    Ty.isWindow src ∧ Ty.isWindow dst ∧ ObjectShape.opening rs src dst = .ok o := by
  cases range with
  | fromBytes raw item =>
    rcases byteKinds raw with rfl | rfl | ⟨_,_,rfl⟩ <;> refine ⟨rfl,rfl,?_⟩ <;>
      simp [ObjectShape.opening,ObjectShape.layoutOf,Reference.ObjectCodec.generated item,Ty.isTypedView] <;> rfl
  | same item =>
    refine ⟨rfl,rfl,?_⟩
    simp [ObjectShape.opening,ObjectShape.layoutOf,Reference.ObjectCodec.generated item,Ty.isTypedView] <;> rfl
  | toBytes raw item plain =>
    rcases byteKinds raw with rfl | rfl | ⟨_,_,rfl⟩ <;> refine ⟨rfl,rfl,?_⟩ <;>
      simp [ObjectShape.opening,ObjectShape.byteLayoutOf,Reference.ObjectCodec.generated item,(implies_iff ..).mpr plain,bind,Except.bind,pure,Except.pure]

private theorem permissions (parent target : Ty) (next : Result Op) :
    (do
      unless target.isWindow do throw "expected a typed view or byte window destination"
      unless parent.isWindow do throw "view.open requires a byte or typed view source"
      if target.isExclusiveView && !parent.isExclusiveView then throw "view.open requires a mutable parent for a mutable child"
      next) = .ok op ↔ parent.isWindow ∧ target.isWindow ∧
        (target.isExclusiveView → parent.isExclusiveView) ∧ next = .ok op := by
  cases target.isWindow <;> cases parent.isWindow <;> cases target.isExclusiveView <;>
    cases parent.isExclusiveView <;> simp [bind,Except.bind,throw,pure,Except.pure]

private theorem integers (parent target : Ty) (required : Bool) (next : Result Op) :
    (do
      if required && !(parent.isIntegerView && target.isByteView) then
        throw "view.int_bytes expects an unrestricted integer view and a byte window"
      next) = .ok op ↔ (required → parent.isIntegerView ∧ target.isByteView) ∧ next = .ok op := by
  cases required <;> cases parent.isIntegerView <;> cases target.isByteView <;>
    simp [bind,Except.bind,throw,pure,Except.pure]

theorem open_iff : Check.openView rs s a b start n ints = .ok op ↔ Opening rs s a b start n op ints := by
  constructor
  · intro ok
    obtain ⟨_,_,more⟩ := bind_iff.mp ok
    obtain ⟨j,src,more⟩ := bind_iff.mp more
    obtain ⟨integer,more⟩ := (integers _ _ _ _).mp more
    obtain ⟨parent,target,edit,more⟩ := (permissions _ _ _).mp more
    obtain ⟨i,loan,more⟩ := bind_iff.mp more
    obtain ⟨repr,shape,more⟩ := bind_iff.mp more
    obtain ⟨x,first,more⟩ := bind_iff.mp more
    obtain ⟨y,count,eq⟩ := bind_iff.mp more
    exact ⟨i,j,_,repr,loan_iff.mp loan,src,integer,edit,capture parent target shape,
      x,y,word_iff.mp first,word_iff.mp count,Except.ok.inj eq⟩
  · rintro ⟨i,j,t,repr,loan,src,integer,edit,range,x,y,first,count,rfl⟩
    obtain ⟨parent,target,shape⟩ := generate range
    refine bind_iff.mpr ⟨i,loan.1.1,?_⟩
    rw [loan.1.2]
    refine bind_iff.mpr ⟨j,src,(integers _ _ _ _).mpr ⟨integer,(permissions _ _ _).mpr ⟨parent,target,edit,?_⟩⟩⟩
    refine bind_iff.mpr ⟨i,loan_iff.mpr loan,bind_iff.mpr ⟨repr,shape,?_⟩⟩
    exact bind_iff.mpr ⟨x,word_iff.mpr first,bind_iff.mpr ⟨y,word_iff.mpr count,rfl⟩⟩

end ViveProofs.CoreSyntax.StorageOp.Arrays
