-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace ViveProofs.Codes.Lookup

/-- Append one byte in most-significant-first order. -/
def push (w : UInt64) (b : UInt8) := (w <<< 8) ||| b.toUInt64

def natural (acc : Nat) (xs : List UInt8) := xs.foldl (fun n b => n*256+b.toNat) acc

def word (xs : List UInt8) := xs.foldl push 0

private theorem shifted (x y : Nat) (bound : y < 256) : (x * 256 ||| y) = x * 256 + y := by
  have lo := Nat.or_mod_two_pow (a := x*256) (b := y) (n := 8)
  have hi := Nat.shiftRight_or_distrib (a := x*256) (b := y) (i := 8)
  simp only [Nat.shiftRight_eq_div_pow] at hi
  simp [Nat.mod_eq_of_lt bound,Nat.div_eq_of_lt bound] at lo hi
  omega

theorem push_eq (small : w.toNat < 2^56) : (push w b).toNat = w.toNat * 256 + b.toNat := by
  have upper := b.toNat_lt
  have small' : w.toNat * 256 < 2^64 := by omega
  unfold push
  rw [UInt64.toNat_or,UInt64.toNat_shiftLeft,UInt8.toNat_toUInt64,Nat.shiftLeft_eq]
  change (w.toNat * 256 % 2^64 ||| b.toNat) = _
  rw [Nat.mod_eq_of_lt small',shifted _ _ upper]

private theorem pack (xs : List UInt8) (w : UInt64) (k : Nat)
    (first : w.toNat < 256^k) (room : k + xs.length ≤ 8) :
    (xs.foldl push w).toNat = natural w.toNat xs := by
  induction xs generalizing w k with
  | nil => rfl
  | cons x xs ih =>
    have available : k ≤ 7 := by simp only [List.length_cons] at room; omega
    have bound := Nat.pow_le_pow_right (n := 256) (by decide) available
    have eq := push_eq (b := x) (Nat.lt_of_lt_of_le first bound)
    have len : k+1+xs.length ≤ 8 := by simp only [List.length_cons] at room; omega
    have size : (push w x).toNat < 256^(k+1) := by
      rw [eq,Nat.pow_succ]
      have byte := x.toNat_lt
      omega
    rw [List.foldl_cons,ih _ _ size len,eq]
    rfl

/-- Up to eight bytes fit in the word and every shift preserves all previous
    bytes. This includes the empty word and a full eight-byte word. -/
theorem word_eq (short : xs.length ≤ 8) : (word xs).toNat = natural 0 xs :=
  pack xs 0 0 (by decide) (by simpa using short)

private theorem one_to_one (xs ys : List UInt8) (size : xs.length = ys.length)
    (eq : natural a xs = natural b ys) : a = b ∧ xs = ys := by
  induction xs generalizing a b ys with
  | nil =>
    cases ys with
    | nil => exact ⟨eq,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨joined,rfl⟩ := ih (a := a*256+x.toNat) (b := b*256+y.toNat) ys (by simpa using size) eq
      have xb := x.toNat_lt
      have yb := y.toNat_lt
      have same : x = y := UInt8.toNat_inj.mp (by omega)
      exact ⟨by omega,by rw [same]⟩

theorem word_iff {xs ys : List UInt8} (size : xs.length = ys.length) (short : xs.length ≤ 8) :
    word xs = word ys ↔ xs = ys := by
  constructor
  · intro eq
    have val := congrArg UInt64.toNat eq
    rw [word_eq short,word_eq (size ▸ short)] at val
    exact (one_to_one xs ys size val).2
  · rintro rfl; rfl

end ViveProofs.Codes.Lookup
