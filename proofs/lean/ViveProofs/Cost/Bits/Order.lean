-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Finite height of sets of bit positions. The budget is their width
    even when an integer encoding is larger than a machine word. -/
namespace ViveProofs.Cost.Bits

def Inside (width bits : Nat) := ∀ i, bits.testBit i → i < width

def Subset (x y : Nat) := ∀ i, x.testBit i → y.testBit i

theorem Subset.refl (x : Nat) : Subset x x := fun _ h => h

theorem Subset.trans (h : Subset x y) (g : Subset y z) : Subset x z := fun i e => g i (h i e)

theorem Subset.eq (h : Subset x y) (g : Subset y x) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ⟨h i,g i⟩

@[simp] theorem addBit (x i j : Nat) : (x ||| (1 <<< i)).testBit j ↔ x.testBit j ∨ j = i := by
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_or,Nat.testBit_two_pow]
  rw [Bool.or_eq_true,decide_eq_true_eq,eq_comm (a := i)]

theorem Inside.full (bits : Nat) : Inside (bits.log2+1) bits := by
  intro i hit
  by_cases h : i < bits.log2+1
  · exact h
  by_cases nz : bits = 0
  · simp [nz] at hit
  have := Nat.testBit_lt_two_pow ((Nat.log2_lt nz).mp (show bits.log2 < i by omega))
  simp_all

theorem Inside.mono (h : Inside n x) (larger : n ≤ m) : Inside m x := fun i hi => Nat.lt_of_lt_of_le (h i hi) larger

theorem Inside.subset (h : Inside n x) (s : Subset y x) : Inside n y := fun i hi => h i (s i hi)

theorem Inside.union (x : Inside n a) (y : Inside n b) : Inside n (a ||| b) := by
  intro i hi
  simp at hi
  exact hi.elim (x i) (y i)

theorem Subset.union (x : Subset a b) (y : Subset c d) : Subset (a ||| c) (b ||| d) := by
  intro i hi
  simp at hi ⊢
  exact hi.imp (x i) (y i)

@[simp] theorem zero (n : Nat) : Inside n 0 := by simp [Inside]

@[simp] theorem empty (x : Nat) : Subset 0 x := by simp [Subset]

def count (width bits : Nat) := (List.range width).countP bits.testBit

theorem count_le (n x : Nat) : count n x ≤ n := by
  unfold count
  exact Nat.le_trans List.countP_le_length (by simp)

private theorem counts (sub : Subset x y) (xs : List Nat) :
    xs.countP x.testBit ≤ xs.countP y.testBit ∧
      (xs.countP x.testBit = xs.countP y.testBit → ∀ i ∈ xs, y.testBit i → x.testBit i) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have := sub i
    simp only [List.countP_cons,List.forall_mem_cons]
    cases a : x.testBit i <;> cases b : y.testBit i <;> simp_all <;> omega

theorem count_strict (bound : Inside n y) (sub : Subset x y) (ne : x ≠ y) :
    count n x < count n y := by
  obtain ⟨le,same⟩ := counts sub (List.range n)
  exact Nat.lt_of_le_of_ne le (fun eq => ne (sub.eq (fun i hi => same eq i (List.mem_range.mpr (bound i hi)) hi)))

theorem count_mono (sub : Subset x y) (n : Nat) : count n x ≤ count n y := (counts sub _).1

end ViveProofs.Cost.Bits
