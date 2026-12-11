-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operations

/-! A field read assembles one byte per disjoint lane. A prefix of the read
    contains the bytes already visited and zeros elsewhere. -/
namespace Vive.Core.CopyBytes
open Reference

private theorem bytes_le (l : ByteLayout) : l.bytes ≤ 8 := by cases l <;> decide

private theorem shift_inside {l : ByteLayout} (inside : i < l.bytes) :
    l.shiftAt i + 8 ≤ 8 * l.bytes := by unfold ByteLayout.shiftAt; split <;> omega

private def lane (x : UInt64) (shift : Nat) : UInt8 := (x >>> shift.toUInt64).toUInt8

private theorem lane_or (x y : UInt64) (k : Nat) :
    lane (x ||| y) k = lane x k ||| lane y k := by
  simp only [lane, UInt64.shiftRight_or, UInt64.toUInt8_or]

/-- A byte contributes only to its own lane, in either byte order. -/
private theorem lane_at (x : UInt8) (l : ByteLayout) (src dst : Nat)
    (hs : src < l.bytes) (hd : dst < l.bytes) :
    lane (x.toUInt64 <<< (l.shiftAt src).toUInt64) (l.shiftAt dst) = if dst = src then x else 0 := by
  have slt := shift_inside hs
  have dlt := shift_inside hd
  have wide := bytes_le l
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro bit h
  simp only [lane, UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, ← BitVec.getLsbD_eq_getElem, h]
  have reduced (k : Nat) (small : k < 64) : (k.toUInt64.toBitVec % 64).toNat = k := by
    change k % 2^64 % 64 = k
    omega
  rw [reduced (l.shiftAt dst) (by omega), reduced (l.shiftAt src) (by omega)]
  by_cases same : dst = src
  · subst dst
    simp [show l.shiftAt src + bit < 64 by omega, show bit < 64 by omega,
      show ¬ l.shiftAt src + bit < l.shiftAt src by omega, Nat.add_sub_cancel_left]
  have apart : l.shiftAt dst + bit < l.shiftAt src ∨ 8 ≤ l.shiftAt dst + bit - l.shiftAt src := by
    unfold ByteLayout.shiftAt
    split <;> omega
  rcases apart with before | after
  · simp [same, before]
  · rw [BitVec.getLsbD_ge x.toBitVec _ after]
    simp [same]

private def packed (bytes : Nat → UInt8) (l : ByteLayout) (n : Nat) :=
  (List.range n).foldl (fun (w : UInt64) k => w ||| ((bytes k).toUInt64 <<< (l.shiftAt k).toUInt64)) 0

/-- The first byte initializes the reference accumulator. Starting at zero
    and inserting that byte in the loop gives the same word. -/
theorem wordAt_eq (v : ByteView) (m : Memory) (i : Nat) (l : ByteLayout) :
    v.wordAt m i l = (List.range l.bytes).foldl (fun w k =>
      w ||| (m.regions[v.region]![v.start + i + k]!.toUInt64 <<< (l.shiftAt k).toUInt64)) 0 := by
  have pos : 0 < l.bytes := by cases l <;> decide
  have lanes : List.range' 0 l.bytes = 0 :: List.range' 1 (l.bytes - 1) := by
    conv => lhs; rw [show l.bytes = (l.bytes - 1) + 1 by omega, List.range'_succ]
  simp [ByteView.wordAt, Id.run, Std.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Range.size, List.range_eq_range', lanes]

private theorem packed_succ (bytes : Nat → UInt8) (l : ByteLayout) (n : Nat) :
    packed bytes l (n+1) = packed bytes l n ||| ((bytes n).toUInt64 <<< (l.shiftAt n).toUInt64) := by
  simp [packed, List.range_succ]

private theorem lane_packed (bytes : Nat → UInt8) (l : ByteLayout) (k n : Nat) (hk : k < l.bytes)
    (hn : n ≤ l.bytes) : lane (packed bytes l n) (l.shiftAt k) = if k < n then bytes k else 0 := by
  induction n with
  | zero => simp [lane, packed]
  | succ n ih =>
    rw [packed_succ, lane_or, lane_at _ l n k (by omega) hk, ih (by omega)]
    by_cases same : k = n
    · subst k; simp
    · simp [same, show k < n+1 ↔ k < n by omega]

/-- A load followed by a store in the same layout preserves each source byte. -/
theorem lane_roundtrip (view : ByteView) (m : Memory) (i lane : Nat) (layout : ByteLayout)
    (inside : lane < layout.bytes) :
    (view.wordAt m i layout >>> (layout.shiftAt lane).toUInt64).toUInt8 =
      m.regions[view.region]![view.start + i + lane]! := by
  rw [wordAt_eq]
  exact (lane_packed (fun k => m.regions[view.region]![view.start + i + k]!) layout lane layout.bytes
    inside (Nat.le_refl _)).trans (if_pos inside)

private theorem packed_lt (bytes : Nat → UInt8) (l : ByteLayout) (n : Nat) (hn : n ≤ l.bytes) :
    (packed bytes l n).toNat < 2^(8*l.bytes) := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    rw [packed_succ, UInt64.toNat_or]
    apply Nat.or_lt_two_pow (ih (by omega))
    have inside := shift_inside (l := l) (i := n) (by omega)
    have wide := bytes_le l
    rw [UInt64.toNat_shiftLeft]
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    simp only [UInt8.toNat_toUInt64, Nat.toUInt64, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    rw [show l.shiftAt n % 2^64 % 64 = l.shiftAt n by omega]
    calc
      _ < 2^8 * 2^(l.shiftAt n) := Nat.mul_lt_mul_of_pos_right (UInt8.toNat_lt _) (Nat.two_pow_pos _)
      _ = 2^(8 + l.shiftAt n) := (Nat.pow_add ..).symm
      _ ≤ 2^(8*l.bytes) := Nat.pow_le_pow_right (by decide) (by omega)

theorem value_fits (view : ByteView) (m : Memory) (i : Nat) (layout : ByteLayout) :
    view.wordAt m i layout ≤ layout.maxValue := by
  have max : layout.maxValue.toNat.succ = 2^(8*layout.bytes) := by cases layout <;> decide
  rw [UInt64.le_iff_toNat_le, wordAt_eq]
  apply Nat.le_of_lt_succ
  rw [max]
  exact packed_lt (fun k => m.regions[view.region]![view.start + i + k]!) layout _ (Nat.le_refl _)

end Vive.Core.CopyBytes
