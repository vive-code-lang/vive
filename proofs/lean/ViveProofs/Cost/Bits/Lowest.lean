-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.BitClosure

/-! The bit extraction used by the lifetime traversal. This argument
    applies to arbitrarily wide masks, including indices above 63. -/
namespace ViveProofs.Cost.Bits

open Vive.Analysis.BitClosure

private theorem odd (x : Nat) : lowest (2*x+1) = 1 := by
  have mask : (2*x+1) &&& (2*x) = 2*x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_succ,show (2*x+1)/2=x by omega]
  simp [lowest,mask]
  omega

private theorem even (x : Nat) : lowest (2*x) = 2*lowest x := by
  have mask : (2*x) &&& (2*x-1) = 2*(x &&& (x-1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_succ,show (2*x-1)/2=x-1 by omega,Nat.testBit_and]
  unfold lowest
  rw [mask]
  omega

structure Removed (x i : Nat) : Prop where
  value : lowest x = 2^i
  present : x.testBit i
  least : ∀ j, x.testBit j → i ≤ j
  rest : ∀ j, (x - lowest x).testBit j ↔ x.testBit j ∧ j ≠ i

private theorem odd_removed (x : Nat) : Removed (2*x+1) 0 := by
  refine ⟨odd x,by simp,by simp,?_⟩
  intro j
  rw [odd]
  cases j <;> simp [Nat.testBit_succ,show (2*x+1)/2=x by omega]

private theorem even_removed (h : Removed x i) : Removed (2*x) (i+1) := by
  refine ⟨by rw [even,h.value,Nat.pow_succ,Nat.mul_comm],by simpa [Nat.testBit_succ] using h.present,?_,?_⟩
  · intro j hj
    cases j with
    | zero => simp at hj
    | succ j => simp [Nat.testBit_succ] at hj; exact Nat.succ_le_succ (h.least j hj)
  · intro j
    rw [even,show 2*x-2*lowest x=2*(x-lowest x) by omega]
    cases j with
    | zero => simp
    | succ j => simpa [Nat.testBit_succ] using h.rest j

private theorem find (x : Nat) (h : x ≠ 0) : ∃ i, Removed x i := by
  by_cases low : x % 2 = 1
  · rw [show x = 2*(x/2)+1 by omega]
    exact ⟨0,odd_removed _⟩
  obtain ⟨i,desc⟩ := find (x/2) (by omega)
  rw [show x = 2*(x/2) by omega]
  exact ⟨i+1,even_removed desc⟩
termination_by x

theorem pop (h : x ≠ 0) : Removed x (lowest x).log2 := by
  obtain ⟨i,desc⟩ := find x h
  rw [desc.value,Nat.log2_two_pow]
  exact desc

end ViveProofs.Cost.Bits
