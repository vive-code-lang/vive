-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Contraction.Parser

/-! The C selection clamps the requested floor to the interval from
live length to capacity. A relocation preserves all live cells and
its size multiplication fits when the old reservation was valid. -/
namespace Vive.C.Resources.Contraction

theorem target_eq (cap : s.capacity < 2^64) (len : s.len ≤ s.capacity) :
    (expected.bound.eval s floor).toNat = min s.capacity (target s floor) := by
  have a : s.capacity.toUInt64.toNat = s.capacity := Nat.mod_eq_of_lt cap
  have b : s.len.toUInt64.toNat = s.len := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt len cap)
  simp only [expected,Bound.eval,Field.value,target,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt,a,b]
  split
  · rw [a]; omega
  · split <;> omega

theorem executes (cap : s.capacity < 2^64) (len : s.len ≤ s.capacity) :
    expected.execute retire alloc s floor w = some (plan alloc s floor w) := by
  let size := expected.bound.eval s floor
  have h : size.toNat = min s.capacity (target s floor) := target_eq cap len
  change (if size = s.capacity.toUInt64 then some Change.retained
    else if size = 0 then some (.cleared s.cleared s.allocation)
    else some (.relocated (Growth.call alloc s (size*w) size))) = _
  unfold plan
  by_cases keep : s.capacity ≤ target s floor
  · have eq : size = s.capacity.toUInt64 := by rw [←Nat.min_eq_left keep,←h]; simp
    simp [keep,eq]
  have lt : target s floor < s.capacity := Nat.lt_of_not_ge keep
  rw [Nat.min_eq_right (Nat.le_of_lt lt)] at h
  have ne : size ≠ s.capacity.toUInt64 := by
    intro same
    rw [same,show s.capacity.toUInt64.toNat = s.capacity from Nat.mod_eq_of_lt cap] at h
    omega
  have nz : size = 0 ↔ target s floor = 0 := by rw [←h]; exact UInt64.toNat_inj.symm
  simp only [ne,keep,nz,↓reduceIte]
  split
  · rfl
  · rw [←h,show size.toNat.toUInt64 = size from UInt64.ofNat_toNat]

theorem contracts (valid : checked header) (api : Header.Checked header)
    (cap : s.capacity < 2^64) (len : s.len ≤ s.capacity) :
    run header alloc s floor w = some (plan alloc s floor w) := by
  have parsed : parse header = some expected := eq_of_beq valid
  simp [run,parsed,api.parsed,Header.links,executes cap len]

theorem asked (change : plan alloc s floor w = .relocated answer) (cap : s.capacity < 2^64)
    (old : s.capacity*w.toNat < 2^64) :
    let n := target s floor
    s.len ≤ n ∧ 0 < n ∧ n < s.capacity ∧
    ∃ r, answer.request = some r ∧ r.before = s.pointer ∧ r.bytes.toNat = n*w.toNat ∧
      r.result = alloc s.pointer r.bytes := by
  simp only [plan] at change
  split at change <;> try contradiction
  rename_i smaller
  split at change <;> try contradiction
  rename_i nonempty
  cases Change.relocated.inj change
  have h : target s floor < s.capacity := by omega
  have fit := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w.toNat (Nat.le_of_lt h)) old
  refine ⟨Nat.le_max_left ..,by omega,h,_,rfl,rfl,?_,rfl⟩
  change ((target s floor).toUInt64*w).toNat = _
  simp only [UInt64.toNat_mul,show (target s floor).toUInt64.toNat = target s floor from Nat.mod_eq_of_lt (Nat.lt_trans h cap),
    Nat.mod_eq_of_lt fit]

end Vive.C.Resources.Contraction
