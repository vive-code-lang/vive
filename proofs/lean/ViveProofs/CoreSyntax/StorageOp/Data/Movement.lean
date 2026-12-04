-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Access
import ViveProofs.CoreSyntax.StorageOp.Guards
import ViveProofs.CoreSyntax.SystemOp.Meaning

/-! A copy may read a direct source or borrow its referent.
    Dropping an input is restricted for an unrooted loan. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data
open Vive.Core
open Check (OperandScope expectTy resolveOrdinaryOp)
open Header (bind_iff)

def Duplicate (rs : List Record) (s : OperandScope) (out src : String) (op : Op) :=
  ∃ j i, SystemOp.Place s src j ∧ SystemOp.Place s out i ∧
    let ty := (s.slot i).ty
    ((s.slot j).ty = Ty.ref ty ∨ (s.slot j).ty = ty) ∧ Admits rs .duplicate ty ∧
      Op.readPlace i j ty ⟨(s.slot j).ty == Ty.ref ty,[]⟩ = op

private theorem acceptable (src : Slot) (ty : Ty) (next : Result Op) :
    (do
      unless src.ty == Ty.ref ty do expectTy src ty
      next) = .ok op ↔ (src.ty = Ty.ref ty ∨ src.ty = ty) ∧ next = .ok op := by
  by_cases h : src.ty = Ty.ref ty
  · simp [h]
  · simp only [beq_iff_eq,h,↓reduceIte,false_or,bind_iff]
    exact ⟨fun ⟨_,t,v⟩ => ⟨SystemOp.expected.mp t,v⟩,fun ⟨t,v⟩ => ⟨(),SystemOp.expected.mpr t,v⟩⟩

theorem dup_iff : resolveOrdinaryOp p s ["dup",out,src] = .ok op ↔ Duplicate p.records s out src op := by
  constructor
  · intro ok
    obtain ⟨j,source,h⟩ := bind_iff.mp ok
    obtain ⟨i,dst,h⟩ := bind_iff.mp h
    obtain ⟨ty,h⟩ := (acceptable (s.slot j) (s.slot i).ty _).mp h
    obtain ⟨_,can,eq⟩ := bind_iff.mp h
    exact ⟨j,i,source,dst,ty,admits_iff.mp can,Except.ok.inj eq⟩
  · rintro ⟨j,i,source,dst,ty,can,rfl⟩
    refine bind_iff.mpr ⟨j,source,bind_iff.mpr ⟨i,dst,(acceptable (s.slot j) (s.slot i).ty _).mpr ⟨ty,?_⟩⟩⟩
    exact bind_iff.mpr ⟨(),admits_iff.mpr can,rfl⟩

def Drop (s : OperandScope) (a : String) (op : Op) :=
  ∃ i, SystemOp.Place s a i ∧ ((s.slot i).ty.isBorrowed → Local s i) ∧ Operation.drop i = op

private theorem permitted (s : OperandScope) (i : Nat) :
    ¬((s.slot i).ty.isBorrowed && i < s.arguments && (s.slot i).origins.isNone) ↔
      ((s.slot i).ty.isBorrowed → Local s i) := by
  cases e : (s.slot i).origins <;> simp [Local,e]

theorem drop_iff : resolveOrdinaryOp p s ["drop",name] = .ok op ↔ Drop s name op := by
  constructor
  · intro h
    obtain ⟨i,slot,h⟩ := bind_iff.mp h
    simp only [pure_bind,refused_bind,forbid,permitted] at h
    exact ⟨i,slot,h.1,Except.ok.inj h.2⟩
  · rintro ⟨i,slot,ok,rfl⟩
    refine bind_iff.mpr ⟨i,slot,?_⟩
    simp only [pure_bind,refused_bind,forbid,permitted]
    exact ⟨ok,rfl⟩

end ViveProofs.CoreSyntax.StorageOp.Data
