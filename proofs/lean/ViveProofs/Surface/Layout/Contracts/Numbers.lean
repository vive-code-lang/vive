-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Domain

/-! The bit test for a signed or unsigned domain is equivalent to
    representing an integer in that domain modulo the word size. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

/-- The word carries a mathematical integer from the written
    interval, encoded modulo the 64-bit word modulus. -/
def Represents (lo hi : Int) (word : Nat) := ∃ x : Int, lo ≤ x ∧ x ≤ hi ∧ x % 2^64 = word

private theorem normalized {x : Int} (lo : -(2^64) ≤ x) (hi : x < 2^64) :
    x % (2^64) = if x < 0 then x+2^64 else x := by
  split <;> omega

theorem within_iff {lo hi : Int} {n : Nat} (bot : -(2^64) ≤ lo) (top : hi < 2^64)
    (order : lo ≤ hi) (word_ : n < 2^64) : within lo hi n ↔ Represents lo hi n := by
  have l := normalized bot (Int.lt_of_le_of_lt order top)
  have r := normalized (Int.le_trans bot order) top
  unfold within Represents
  rw [l,r]
  by_cases left : lo < 0
  · by_cases right : hi < 0
    · simp only [if_pos left,if_pos right,if_neg (show ¬(lo < 0 ∧ 0 ≤ hi) by omega)]
      constructor
      · intro range
        exact ⟨(n : Int) - 2^64,by omega,by omega,by omega⟩
      · rintro ⟨x,low,high,enc⟩
        omega
    · simp only [if_pos left,if_neg right,if_pos (show lo < 0 ∧ 0 ≤ hi by omega)]
      constructor
      · rintro (low|high)
        · exact ⟨n,by omega,by omega,by omega⟩
        · exact ⟨(n : Int) - 2^64,by omega,by omega,by omega⟩
      · rintro ⟨x,low,high,enc⟩
        by_cases neg : x < 0 <;> omega
  · have right : ¬hi < 0 := by omega
    simp only [if_neg left,if_neg right,if_neg (show ¬(lo < 0 ∧ 0 ≤ hi) by omega)]
    constructor
    · intro range
      exact ⟨n,by omega,by omega,by omega⟩
    · rintro ⟨x,low,high,enc⟩
      omega

theorem number_iff {lo hi : Int} (at_ : word v off = some x)
    (bot : -(2^64) ≤ lo) (top : hi < 2^64) (order : lo ≤ hi) :
    Number v off lo hi ↔ Represents lo hi x.toNat := by
  have mod_ : x.toNat < 2^64 := x.toNat_lt
  unfold Number
  simp only [at_,Option.some.injEq,exists_eq_left']
  rw [within_iff bot top order mod_]
  constructor
  · rintro (⟨rfl,rfl⟩|rep)
    · exact ⟨x.toNat,by omega,by omega,by omega⟩
    · exact rep
  · exact .inr

end ViveProofs.Surface.Layout.Contracts
