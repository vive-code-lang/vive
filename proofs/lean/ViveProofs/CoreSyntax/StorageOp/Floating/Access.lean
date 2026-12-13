-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Scope
import Vive.Core.Check.Resolve.Scalar

/-! A floating register has a declared IEEE precision. A
    conversion to that precision copies its encoding. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open Vive.IEEE (Precision)

theorem float_iff : (s : OperandScope).float n = .ok (i,p) ↔ Typed s n (.fp p) i := by
  constructor
  · intro ok
    obtain ⟨j,index,rest⟩ := Header.bind_iff.mp ok
    split at rest
    · cases rest; exact ⟨index,by assumption⟩
    · cases rest
  · rintro ⟨hit,eq⟩
    refine Header.bind_iff.mpr ⟨i,hit,?_⟩
    rw [eq]; rfl

def Numeric (s : OperandScope) (name : String) : Arg → Prop
  | .lit w => Physical.Numeral name w.toNat
  | .reg i => SystemOp.Unnumbered name ∧ SystemOp.Place s name i

theorem numeric_iff : Check.numericOperand s name = .ok a ↔ Numeric s name a := by
  constructor
  · intro ok
    obtain ⟨value,hit,eq⟩ := Header.bind_iff.mp ok
    cases value with
    | some w => cases eq; exact Physical.word_iff.mp hit
    | none =>
      change (do return (.reg (← s.index name) : Arg)) = .ok a at eq
      obtain ⟨_,place,eq⟩ := Header.bind_iff.mp eq
      cases eq; exact ⟨SystemOp.unnumbered.mp hit,place⟩
  · intro h
    cases a with
    | lit => simp [Check.numericOperand,Physical.word_iff.mpr h,bind,Except.bind,pure,Except.pure]
    | reg i =>
      have index : s.index name = .ok i := h.2
      simp [Check.numericOperand,SystemOp.unnumbered.mpr h.1,index,bind,Except.bind,pure,Except.pure]

theorem numeric_word (h : Named s n) (a : Numeric s n x) : Word n := by
  cases x with
  | lit => exact .inr ⟨_,a⟩
  | reg i => exact .inl (h i a.2)

def Integer (s : OperandScope) (name : String) (a : Arg) (r : IntRep) :=
  Numeric s name a ∧
    ∃ d, ((match a with | .lit _ => Ty.word | .reg i => (s.slot i).ty) : Ty).intDomain? = some d ∧ d.rep = r

theorem integer_iff : Check.floatInteger s name = .ok (a,r) ↔ Integer s name a r := by
  unfold Check.floatInteger Integer
  constructor
  · intro ok
    obtain ⟨x,hit,rest⟩ := Header.bind_iff.mp ok
    dsimp only at rest
    split at rest <;> try contradiction
    cases Except.ok.inj rest
    exact ⟨numeric_iff.mp hit,_,by assumption,rfl⟩
  · rintro ⟨hit,d,type_,rfl⟩
    refine Header.bind_iff.mpr ⟨_,numeric_iff.mpr hit,?_⟩
    cases a <;> dsimp only at type_ ⊢ <;> rw [type_] <;> rfl

def Convert (s : OperandScope) (dst : Precision) (target : Nat) (name : String) (out : Op) :=
  ∃ j src, Typed s name (.fp src) j ∧
    .scalar target (if dst == src then .copy j else .convert src dst j) = out

end ViveProofs.CoreSyntax.StorageOp.Floating
