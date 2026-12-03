-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Product.Wide

/-! Splitting each operand into two base-2^32 digits yields three
partial products and a carry into the high word. -/
namespace ViveProofs.Renderer.Product.Limbs

def digit (x : Nat) := x % 2^32
def rest (x : Nat) := x / 2^32

def ll (a b : Nat) := digit a * digit b
def hl (a b : Nat) := rest a * digit b
def lh (a b : Nat) := digit a * rest b
def hh (a b : Nat) := rest a * rest b

def carry (a b : Nat) := rest (ll a b) + digit (hl a b) + digit (lh a b)
def high (a b : Nat) := hh a b + rest (hl a b) + rest (lh a b) + rest (carry a b)
def low (a b : Nat) := digit (carry a b) * 2^32 + digit (ll a b)

theorem digit_lt (a : Nat) : digit a < 2^32 := Nat.mod_lt a (by decide)

theorem rest_lt (size : a < 2^64) : rest a < 2^32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr size

theorem mul_lt (x : a < 2^32) (y : b < 2^32) : a*b < 2^64 := by
  change a*b < 2^32 * 2^32
  exact Nat.mul_lt_mul_of_lt_of_le x (Nat.le_of_lt y) (by decide)

private theorem split_word (x : Nat) : rest x * 2^32 + digit x = x := by unfold rest digit; omega

private theorem initial (a b : Nat) : hh a b * 2^64 + (hl a b + lh a b) * 2^32 + ll a b = a*b := by
  calc
    _ = (rest a * 2^32 + digit a) * (rest b * 2^32 + digit b) := by
      unfold hh hl lh ll
      simp only [show 2^64 = 2^32*2^32 from rfl, Nat.add_mul,Nat.mul_add]
      ac_rfl
    _ = a*b := by rw [split_word,split_word]

theorem recombine (a b : Nat) : high a b * 2^64 + low a b = a*b := by
  have first := initial a b
  have under := split_word (ll a b)
  have left := split_word (hl a b)
  have right := split_word (lh a b)
  have extra := split_word (carry a b)
  change _ + _ = rest (ll a b) + digit (hl a b) + digit (lh a b) at extra
  unfold high low
  omega

theorem low_lt (a b : Nat) : low a b < 2^64 := by
  have first := digit_lt (carry a b)
  have second := digit_lt (ll a b)
  unfold low
  omega

theorem high_exact (a b : UInt64) : high a.toNat b.toNat = (upper a b).toNat := by
  have r := recombine a.toNat b.toNat
  have l := low_lt a.toNat b.toNat
  rw [quotient]
  unfold amount
  omega

theorem low_exact (a b : UInt64) : low a.toNat b.toNat = (a*b).toNat := by
  have r := recombine a.toNat b.toNat
  have l := low_lt a.toNat b.toNat
  rw [UInt64.toNat_mul]
  omega

theorem carry_lt (a b : Nat) : carry a b < 2^64 := by
  have u := rest_lt (mul_lt (digit_lt a) (digit_lt b))
  have v := digit_lt (hl a b)
  have w := digit_lt (lh a b)
  unfold carry ll
  omega

theorem combined (carry low : Nat) : (carry * 2^32 % 2^64) ||| digit low = digit carry * 2^32 + digit low := by
  have same : carry * 2^32 % 2^64 = digit carry * 2^32 := by unfold digit; omega
  rw [same,Nat.mul_comm (digit carry)]
  exact (Nat.two_pow_add_eq_or_of_lt (digit_lt low) _).symm

end ViveProofs.Renderer.Product.Limbs
