-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Literal

/-! Casts, bit conversions and comparisons obtain their input
    representation from the first indexed register operand. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (OperandScope integerSource)

def FirstRegister (scope : OperandScope) (i : Nat) : List String → Prop
  | [] => False
  | a::args => Candidate scope a i ∨ (¬∃ j, Candidate scope a j) ∧ FirstRegister scope i args

theorem firstRegister_iff : args.findSome? (s : OperandScope).integerRegister? = some i ↔
    FirstRegister s i args := by
  induction args with
  | nil => simp [FirstRegister]
  | cons a args ih =>
    simp only [FirstRegister,←candidate_iff,←ih,List.findSome?]
    cases s.integerRegister? a <;> simp

def Infers (fn : IntFn) := fn = .cast ∨ fn = .bits ∨ fn.compares

private theorem infers_iff : (fn.compares || fn == .cast || fn == .bits) ↔ Infers fn := by
  cases fn <;> simp [Infers,IntFn.compares] <;> decide

def Source (s : OperandScope) (fn : IntFn) (target : Ty) (args : List String) (src : Ty) :=
  (Infers fn ∧ ∃ i, FirstRegister s i args ∧ (s.slot i).ty = src) ∨
  (¬Infers fn ∧ target = src)

theorem source_iff : integerSource scope fn target args = .ok t ↔ Source scope fn target args t := by
  unfold integerSource Source
  by_cases h : Infers fn
  · simp only [infers_iff,h,↓reduceIte,not_true_eq_false,true_and,false_and,or_false,←firstRegister_iff]
    cases args.findSome? scope.integerRegister? <;> simp [throw,pure,Except.pure,bind,Except.bind]
  · simp only [infers_iff,h,↓reduceIte]; simp [bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.StorageOp.Integer
