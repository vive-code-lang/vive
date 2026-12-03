-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Natural
import Vive.Frontend.Nominal

/-! The zero test after clearing the low set bit characterizes
    exactly the positive powers of two, for arbitrary naturals. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal

def Power (n : Nat) := ∃ k : Nat, n = 2 ^ k

private theorem shift (n : Nat) : n > 0 → n &&& (n-1) = 0 → Power n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro positive clear
    have high : n / 2 &&& ((n-1) / 2) = 0 := by rw [← Nat.and_div_two,clear]
    by_cases odd : n % 2 = 1
    · rw [show (n-1)/2 = n/2 by omega,Nat.and_self] at high
      exact ⟨0,by omega⟩
    rw [show (n-1)/2 = n/2-1 by omega] at high
    obtain ⟨i,eq⟩ := ih (n/2) (by omega) (by omega) high
    exact ⟨i+1,by rw [Nat.pow_succ,←eq]; omega⟩

theorem power_iff (n : Nat) : n > 0 ∧ n &&& (n-1) = 0 ↔ Power n := by
  constructor
  · rintro ⟨p,h⟩; exact shift n p h
  · rintro ⟨i,rfl⟩
    refine ⟨by exact Nat.two_pow_pos i,?_⟩
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases eq : i = j <;> simp [Nat.testBit_two_pow,eq]

def Aligned (text : String) (n : Nat) := Text.Natural text n ∧ Power n

theorem alignment_iff : Vive.Frontend.RecordSource.readAlignment text = .ok n ↔ Aligned text n := by
  unfold Vive.Frontend.RecordSource.readAlignment Aligned
  rw [←Text.toNat_iff,←power_iff]
  cases text.toNat? with
  | none => simp [throw]
  | some m =>
    by_cases valid : m > 0 ∧ m &&& (m-1) = 0 <;> simp [valid,pure,Except.pure,throw,bind,Except.bind]
    all_goals intro eq; subst m
    · exact valid
    · exact fun pos zero => valid ⟨pos,zero⟩

end ViveProofs.CoreSyntax.Physical.Nominal
