-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope
import Vive.Core.Check.Resolve

/-! A loan of a fixed array carries its element count and type.
    An exclusive view needs an owned array. A byte view uses an
    octet array. Typed views retain the source element type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Generated
open Vive.Core
open Check (OperandScope)
open Header (bind_iff)

def Permitted (actual formal elem : Ty) :=
  (actual.isLoan = false ∨ formal.isExclusiveView = false) ∧
    (ObjectShape.scalar elem).bytePlain ∧
    (formal = Ty.view true elem ∨ formal = Ty.view false elem ∨ elem = Ty.octet ∧ formal.isByteView)

def ArrayLoan (actual formal : Ty) (count : Nat) (elem : Ty) :=
  actual.referent = Ty.array count elem ∧ Permitted actual formal elem

private theorem permission (e : actual.referent = Ty.array n t) :
    actual.arrayLoan? formal = some (n,t) ↔ Permitted actual formal t := by
  simp [Ty.arrayLoan?,e,Permitted,guard,Option.bind_eq_some,or_assoc]
  cases actual.isLoan <;> by_cases l : formal = Ty.view true t <;> by_cases r : formal = Ty.view false t <;> simp [l,r]

theorem array_iff : actual.arrayLoan? formal = some (n,t) ↔ ArrayLoan actual formal n t := by
  constructor
  · intro ok
    have e := (Ty.arrayLoan_spec ok).1
    exact ⟨e,(permission e).mp ok⟩
  · rintro ⟨e,p⟩; exact (permission e).mpr p

def emit (lend : Bool) (root dst n : Nat) (t formal : Ty) : Op :=
  .object (if lend then .lend dst root n t else .restore root dst n t formal.isExclusiveView)

def Transfer (s : OperandScope) (lend : Bool) (view src : String) (op : Op) :=
  ∃ j i n t, SystemOp.Place s src j ∧ SystemOp.Place s view i ∧
    ArrayLoan (s.slot j).ty (s.slot i).ty n t ∧ emit lend j i n t (s.slot i).ty = op

theorem transfer_iff (s : OperandScope) (lend : Bool) (view src : String) :
    (do
      let root ← s.index src
      let dst ← s.index view
      let ty := (s.slot dst).ty
      let some (count,elem) := (s.slot root).ty.arrayLoan? ty | throw "incompatible array loan"
      return emit lend root dst count elem ty) = .ok op ↔ Transfer s lend view src op := by
  constructor
  · intro ok
    obtain ⟨j,r,h⟩ := bind_iff.mp ok
    obtain ⟨i,d,h⟩ := bind_iff.mp h
    dsimp only at h
    split at h <;> try contradiction
    rename_i n t loan
    exact ⟨j,i,n,t,r,d,array_iff.mp loan,Except.ok.inj h⟩
  · rintro ⟨j,i,n,t,r,d,loan,rfl⟩
    refine bind_iff.mpr ⟨j,r,bind_iff.mpr ⟨i,d,?_⟩⟩
    dsimp only; rw [array_iff.mpr loan]; rfl

end ViveProofs.CoreSyntax.StorageOp.Generated
