-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Tree

namespace ViveProofs.Libraries.BTree

namespace Repack

/-- A subtree with h levels below its root fits h+1 digits in
    base ten. Away from the root, each node has at least four keys. -/
structure Size (addr h n : Nat) : Prop where
  low : if addr = 20 then h = 0 ∨ 10^h ≤ n else 5^(h+1) ≤ n+1
  high : n < 10^(h+1)

def minimum (a : Nat) := if a=20 then 2 else 5
def children (a h n : Nat) := max (n / 10^h + 1) (minimum a)
def credit (a n : Nat) := if a=20 then n else n-4

theorem Size.filled (x : Size a h n) (other : a ≠ 20) : 4 ≤ n := by
  have low := x.low
  rw [if_neg other] at low
  have : 5^1 ≤ 5^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The digit search stays in range even on its final comparison. -/
theorem digitFits (space : 40+5*n < UInt64.size) (low : 10^k ≤ max 1 n) : 10^(k+1) < UInt64.size := by
  have size : UInt64.size = 18446744073709551616 := rfl
  have ten : 10^19 = 10000000000000000000 := by decide
  have bound : k < 19 := by
    by_cases small : k < 19
    · exact small
    have high : 10^19 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have high : 10^(k+1) ≤ 10^19 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- With one separator between children, the child sizes plus one
    must sum to n+1. A child's range is [5^h, 10^h] in these units. -/
structure Fanout (addr h n w : Nat) : Prop where
  low : minimum addr ≤ w
  high : w ≤ 10
  enough : w * 5^h ≤ n+1
  room : n+1 ≤ w * 10^h

theorem Fanout.two (g : Fanout a h n w) : 2 ≤ w := by
  have := g.low
  unfold minimum at this
  split at this <;> omega

theorem Size.fanout (ok : Size a (h+1) n) : Fanout a (h+1) n (children a (h+1) n) := by
  let u := 10^(h+1)
  let minKeys := 5^(h+1)
  let d := n/u
  have pos : 0 < u := Nat.pow_pos (by decide)
  have double : 2*minKeys ≤ u := by
    have short : 5^h ≤ 10^h := Nat.pow_le_pow_left (by decide) h
    simp only [minKeys,u,Nat.pow_succ]
    omega
  have max_ : d < 10 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    simpa only [u,Nat.pow_succ,Nat.mul_comm] using ok.high
  have min_ : minimum a * minKeys ≤ n+1 := by
    have := ok.low
    unfold minimum
    by_cases root : a=20
    · rw [if_pos root] at this ⊢
      change h+1=0 ∨ u ≤ n at this
      omega
    rw [if_neg root] at this ⊢
    simpa [minKeys,Nat.pow_succ,Nat.mul_comm] using this
  have enough : (d+1)*minKeys ≤ n+1 := by
    by_cases zero : d=0
    · have : 1 ≤ minimum a := by unfold minimum; split <;> omega
      rw [zero]
      exact Nat.le_trans (Nat.mul_le_mul_right _ this) min_
    have reach : d*u ≤ n := Nat.div_mul_le_self n u
    have sum : (d+1)*minKeys ≤ (d*2)*minKeys := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc] at sum
    have := Nat.mul_le_mul_left d double
    omega
  have room : n+1 ≤ (d+1)*u := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self d)
  let w := max (d+1) (minimum a)
  change Fanout a (h+1) n w
  refine ⟨Nat.le_max_right ..,?_,?_,Nat.le_trans room (Nat.mul_le_mul_right u (Nat.le_max_left ..))⟩
  · unfold w minimum; split <;> omega
  · change w*minKeys ≤ n+1
    unfold w
    rcases Nat.le_total (d+1) (minimum a) with lt|gt
    · rw [Nat.max_eq_right lt]; exact min_
    · rw [Nat.max_eq_left gt]; exact enough

end Repack

end ViveProofs.Libraries.BTree
