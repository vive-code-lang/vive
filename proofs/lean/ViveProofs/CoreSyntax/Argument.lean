-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Bank
import ViveProofs.Text.Natural

/-! A named operand selects the first corresponding slot. The bank
    operand reader also accepts a decimal literal in the word range. -/
namespace ViveProofs.CoreSyntax
open Vive.Frontend
open Vive.Core.IR (Arg)
open Text

def Index (names : List String) (word : String) (i : Nat) :=
  ∃ h : i < names.length, names[i] = word ∧ ∀ j (earlier : j < i), names[j] ≠ word

theorem nameIndex_iff : nameIndex kind word names = .ok i ↔ Index names word i := by
  have select : nameIndex kind word names = .ok i ↔ names.findIdx? (· == word) = some i := by
    unfold nameIndex
    cases names.findIdx? (· == word) <;> simp
  simp only [select,List.findIdx?_eq_some_iff_getElem,beq_iff_eq,Index]

inductive Argument (names : List String) (word : String) : Arg → Prop where
  | literal (digits : Natural word n) (fits : n < 2^64) : Argument names word (.lit n.toUInt64)
  | place (symbolic : ∀ n, ¬Natural word n) (known : Index names word i) : Argument names word (.reg i)

theorem wordArg_iff : wordArg names word = .ok value ↔ Argument names word value := by
  unfold wordArg
  constructor
  · cases parsed : word.toNat? with
    | some n =>
      by_cases fits : n < 2^64
      · simp only [fits, if_true,bind,Except.bind,pure,Except.pure,Except.ok.injEq]
        rintro rfl
        exact .literal ((toNat_iff word).mp parsed) fits
      · simp only [fits,if_false,throw,bind,Except.bind]
        intro h; cases h
    | none =>
      cases idx : nameIndex "slot" word names <;> simp [idx,pure,Except.pure,bind,Except.bind]
      rintro rfl
      exact .place (by simp [← toNat_iff,parsed]) (nameIndex_iff.mp idx)
  · intro arg
    cases arg with
    | literal digits fits =>
      rw [(toNat_iff word).mpr digits]
      simp only [fits,if_true,bind,Except.bind,pure,Except.pure]
    | place symbolic known =>
      have empty : word.toNat? = none := by
        cases parsed : word.toNat? with
        | none => rfl
        | some n => exact (symbolic _ ((toNat_iff word).mp parsed)).elim
      rw [empty,nameIndex_iff.mpr known]
      rfl

theorem literal_value (parsed : wordArg names word = .ok (.lit value)) : Natural word value.toNat := by
  cases wordArg_iff.mp parsed with
  | literal digits fits =>
    have exact_ := UInt64.toNat_ofNat_of_lt fits
    exact exact_.symm ▸ digits

end ViveProofs.CoreSyntax
