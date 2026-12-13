-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Integer
import ViveProofs.CoreSyntax.SystemOp.Scope

/-! Integer operations use the width and range of the program's
    type. Comparisons target a Boolean slot with a full word
    result domain. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (OperandScope integerTarget integerDomain)

inductive Domain : Ty → IntDomain → Prop where
  | word : Domain .word .word
  | octet : Domain .octet .octet
  | integer : Domain (.integer d) d.storage

theorem domain_iff : integerDomain t = .ok d ↔ Domain t d := by
  constructor
  · unfold integerDomain Ty.intDomain?
    split <;> intro h <;> cases h <;> constructor
  · intro h
    cases h <;> rfl

def ResultDomain (fn : IntFn) (t : Ty) (dst : IntDomain) :=
  if fn.compares then t = .boolean ∧ dst = .word else Check.widthAllowed t fn ∧ Domain t dst

theorem result_iff : integerTarget s fn i = .ok dst ↔ ResultDomain fn (s.slot i).ty dst := by
  unfold integerTarget ResultDomain
  split
  · simp only [Header.bind_iff,pure,Except.pure,Except.ok.injEq]
    constructor
    · rintro ⟨⟨⟩,h,rfl⟩; exact ⟨SystemOp.expected.mp h,rfl⟩
    · rintro ⟨h,rfl⟩; exact ⟨(),SystemOp.expected.mpr h,rfl⟩
  · by_cases width : Check.widthAllowed (s.slot i).ty fn <;> simp [width,domain_iff] <;> intro bad <;> cases bad

def Enabled (fn : IntFn) (dst : IntDomain) :=
  fn.checked ∨ fn = .set ∨ dst = .full dst.rep

theorem equal_set : (fn == IntFn.set) ↔ fn = .set := by cases fn <;> simp <;> decide

theorem enabled_iff : (fn.checked || fn == .set || dst.unrestricted) ↔ Enabled fn dst := by
  simp [Enabled,IntDomain.unrestricted,equal_set,or_assoc]

def InRange (src : IntDomain) (assign : Bool) (n : Int) :=
  src.rep.lower ≤ n ∧ n ≤ src.rep.upper ∧ (assign → src.lo ≤ n ∧ n ≤ src.hi)

theorem inRange_iff : ((IntDomain.full src.rep).contains n && (!assign || src.contains n)) ↔
    InRange src assign n := by
  cases assign <;> simp [InRange,IntDomain.full,IntDomain.contains,and_assoc]

end ViveProofs.CoreSyntax.StorageOp.Integer
