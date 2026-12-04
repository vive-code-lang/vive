-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Integer
import ViveProofs.CoreSyntax.StorageOp.Scope

/-! A minus sign introduces a signed decimal operand. Other
    literal operands use the bounded unsigned word syntax. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (intLiteral? OperandScope)
open SystemOp (Unnumbered)

def Number (text : String) (n : Int) :=
  if text.startsWith "-" then Text.Signed text n
  else ∃ w : UInt64, Physical.Numeral text w.toNat ∧ n = Int.ofNat w.toNat

def RegisterText (text : String) :=
  if text.startsWith "-" then ¬∃ n, Text.Signed text n
  else Unnumbered text

theorem number_iff : intLiteral? text = .ok (some n) ↔ Number text n := by
  unfold Number intLiteral?
  split
  · simp [Text.decimalInt_iff,pure,Except.pure]
  · simp only [←Physical.word_iff]
    cases wordLiteral? text with
    | error _ => simp [bind,Except.bind,pure,Except.pure]
    | ok value => cases value <;> simp [bind,Except.bind,pure,Except.pure,eq_comm]

theorem register_iff : intLiteral? text = .ok none ↔ RegisterText text := by
  unfold RegisterText intLiteral?
  split
  · simp only [←Text.decimalInt_iff]; cases decimalInt? text <;> simp [pure,Except.pure]
  · rw [←SystemOp.unnumbered]
    cases wordLiteral? text with
    | error _ => simp [bind,Except.bind,pure,Except.pure]
    | ok value => cases value <;> simp [bind,Except.bind,pure,Except.pure]

theorem Number.valid (h : Number text n) : Role.integer.valid text := by
  unfold Number at h
  split at h
  · exact .inr ⟨by assumption,n,h⟩
  · obtain ⟨w,v,_⟩ := h
    exact .inl (.inr ⟨w,v⟩)

/-- Source-type inference uses the first indexed operand lacking
    a numerical value. The operand reader checks literal errors. -/
def Candidate (s : OperandScope) (text : String) (i : Nat) :=
  SystemOp.Place s text i ∧ ¬∃ n, Number text n

theorem candidate_iff : (s : OperandScope).integerRegister? text = some i ↔ Candidate s text i := by
  unfold OperandScope.integerRegister? Candidate SystemOp.Place
  simp only [←number_iff]
  cases s.index text <;> cases intLiteral? text with
  | error e => simp [Except.toOption,Option.join,guard,failure]
  | ok value => cases value <;> simp [Except.toOption,Option.join,guard,failure]

end ViveProofs.CoreSyntax.StorageOp.Integer
