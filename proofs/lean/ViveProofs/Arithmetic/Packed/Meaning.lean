-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Model

/-!
# VC-001 · Packed unsigned fields

A packed word has 64/k digits in base 2^k, starting at the low end.
The element rules below operate on ordinary natural numbers. `meaning`
reassembles the result with positional weights, except that reductions
sum the terms at full precision and take the low word once at the end.
-/

namespace ViveProofs.Arithmetic.Packed
open Vive.Core.IR

/-- The digit at position i of n in base 2^k. -/
def field (k n i : Nat) := n / 2 ^ (i * k) % 2 ^ k

theorem field_lt (k n i : Nat) : field k n i < 2 ^ k :=
  Nat.mod_lt _ (Nat.two_pow_pos k)

def reduces (op : LaneOp) : Bool := op matches .sum | .dot

/-- For field operations this is the output digit at i. For reductions
    it is the summand, which can exceed the field width. -/
def term (op : LaneOp) (k a b i : Nat) : Nat :=
  let x := field k a i
  let y := field k b i
  let m := 2 ^ k
  let half := 64 / k / 2
  match op with
  | .add => (x + y) % m
  | .sub => (m + x - y) % m
  | .mul => x * y % m
  | .addSat => min (m - 1) (x + y)
  | .subSat => x - y
  | .min => min x y
  | .max => max x y
  | .absdiff => max x y - min x y
  | .avg => (x + y) / 2
  | .avgUp => (x + y + 1) / 2
  | .shl => x * 2 ^ (b % k) % m
  | .shr => x / 2 ^ (b % k)
  | .splat => field k a 0
  | .widenLo => if i % 2 = 0 then field k a (i / 2) else 0
  | .widenHi => if i % 2 = 0 then field k a (half + i / 2) else 0
  | .pack => if i < half then field k a (2 * i) else field k b (2 * (i - half))
  | .sum => x
  | .dot => x * y

theorem term_lt (packed : reduces op = false) (k a b i : Nat) :
    term op k a b i < 2 ^ k := by
  have positive := Nat.two_pow_pos k
  have x := field_lt k a i
  have y := field_lt k b i
  cases op <;> simp only [term] <;> first
    | contradiction
    | exact Nat.mod_lt _ positive
    | exact field_lt ..
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) x
    | split <;> first | exact field_lt .. | exact positive
    | omega

/-- Positional sum of n digits, least significant first. -/
def assemble (k : Nat) (f : Nat → Nat) (n : Nat) :=
  ((List.range n).map fun i => f i * 2 ^ (i * k)).sum

/-- The whole-word value specified by the packed operation. -/
def meaning (op : LaneOp) (width : LaneWidth) (a b : Nat) : Nat :=
  let k := width.bits
  let count := 64 / k
  let f := term op k a b
  if reduces op then ((List.range count).map f).sum % 2 ^ 64
  else assemble k f count

theorem sum_snoc (as : List Nat) (a : Nat) :
    (as ++ [a]).sum = as.sum + a := by
  induction as with
  | nil => simp
  | cons hd tl ih => simp [ih, Nat.add_assoc]

theorem assemble_succ (k : Nat) (f : Nat → Nat) (n : Nat) :
    assemble k f (n + 1) = assemble k f n + f n * 2 ^ (n * k) := by
  simp [assemble, List.range_succ, sum_snoc]

theorem assemble_lt (k : Nat) (f : Nat → Nat) (n : Nat) (digit : ∀ i, f i < 2 ^ k) :
    assemble k f n < 2 ^ (n * k) := by
  induction n with
  | zero => simp [assemble]
  | succ n ih =>
    rw [assemble_succ]
    calc
      _ < 2 ^ (n * k) + f n * 2 ^ (n * k) := Nat.add_lt_add_right ih _
      _ = (f n + 1) * 2 ^ (n * k) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ 2 ^ k * 2 ^ (n * k) := Nat.mul_le_mul_right _ (digit n)
      _ = 2 ^ ((n + 1) * k) := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]

private theorem field_add_high (hi : (i + 1) * k ≤ p) (x a : Nat) :
    field k (x + a * 2 ^ p) i = field k x i := by
  have factor : 2 ^ p = 2 ^ (p - (i + 1) * k) * 2 ^ k * 2 ^ (i * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    simp only [Nat.add_mul, Nat.one_mul] at hi ⊢
    omega
  rw [field, field, factor, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

/-- Assemble and then project a digit. All other fields disappear. -/
theorem field_assemble (k : Nat) (f : Nat → Nat) (n i : Nat) (index : i < n)
    (digit : ∀ j, f j < 2 ^ k) : field k (assemble k f n) i = f i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [assemble_succ]
    by_cases last : i = n
    · subst i
      rw [field, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (assemble_lt k f n digit), Nat.zero_add, Nat.mod_eq_of_lt (digit n)]
    · have smaller : i < n := by omega
      rw [field_add_high (Nat.mul_le_mul_right k smaller), ih smaller]

end ViveProofs.Arithmetic.Packed
