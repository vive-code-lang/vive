-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Form
import ViveProofs.Renderer.Views.Mapping.Expressions

/-! An inferred form denotes the exact C word obtained from an
    immutable origin, a constant displacement and a column stride.
    Modulo reduction occurs at the word boundary. -/
namespace ViveProofs.Renderer.Views.Affine
open Vive C.Views C.Views.Affine
variable {a b c : Form} {base : Slots} {i : UInt64}

def sourceAt (s : Slots) (key : Option Nat) := ((key.bind (readWord s)).getD 0).toNat

def natural (a : Form) (s : Slots) (i : UInt64) := sourceAt s a.base + i.toNat/a.divisor*a.step + a.offset

def denotes (a : Form) (s : Slots) (i : UInt64) := (natural a s i).toUInt64

@[simp] theorem column : denotes col base i = i := by simp [denotes,natural,col,sourceAt]
@[simp] theorem advanced_ : denotes advanced base i = i+1 := by simp [denotes,natural,advanced,sourceAt]
@[simp] theorem number : denotes (num n) base i = n := by simp [denotes,natural,num,sourceAt]
theorem original (h : readWord base j = some v) : denotes (source j) base i = v := by simp [denotes,natural,source,sourceAt,h]

private theorem plus (h : a.plus b = some c) : denotes c base i = denotes a base i + denotes b base i := by
  have eq : natural c base i = natural a base i + natural b base i := by
    unfold Form.plus at h
    have group {d} (hd : d = if a.step=0 then b.divisor else a.divisor)
        (bound : ¬(a.divisor ≠ b.divisor ∧ a.step ≠ 0 ∧ b.step ≠ 0)) :
        i.toNat / d * (a.step+b.step) = i.toNat / a.divisor * a.step + i.toNat / b.divisor * b.step := by
      rw [hd]
      by_cases az : a.step=0
      · simp [az]
      by_cases bz : b.step=0
      · simp [az,bz]
      have same : a.divisor=b.divisor := by by_cases e : a.divisor=b.divisor; exact e; exact (bound ⟨e,az,bz⟩).elim
      simp [same,Nat.mul_add]
    by_cases test_ : a.divisor ≠ b.divisor ∧ a.step ≠ 0 ∧ b.step ≠ 0
    · simp [test_] at h
    rw [if_neg test_] at h
    cases left : a.base <;> cases right : b.base <;> simp [guard,left,right] at h
    all_goals try contradiction
    all_goals subst c; simp [natural,sourceAt,left,right,group rfl test_] <;> omega
  simp [denotes,eq]

private theorem times (h : a.times k = some c) : denotes c base i = denotes a base i * k.toUInt64 := by
  have eq : natural c base i = natural a base i * k := by
    unfold Form.times at h
    cases src : a.base <;> simp [src] at h
    subst c
    simp [natural,sourceAt,src,Nat.add_mul,Nat.mul_assoc]
  simp [denotes,eq]

private theorem fixed (h : b.literal) : denotes b base i = b.offset.toUInt64 := by
  simp [denotes,natural,h.1,h.2,sourceAt]

private theorem power (x y : UInt64) : x * (2 ^ (y % 64).toNat : Nat).toUInt64 = x <<< (y % 64) := by
  have bound : (y % 64).toNat < 64 := by simp; omega
  have size : 2 ^ (y % 64).toNat < 2^64 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show (y%64).toNat ≤ 63 by omega)) (by decide)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound,UInt64.toNat_ofNat_of_lt' size]

theorem binary_ok (h : C.Views.Affine.binary op a b = some c) :
    denotes c base i = op.eval (denotes a base i) (denotes b base i) := by
  cases op <;> try contradiction
  case add => exact plus h
  case mul =>
    unfold C.Views.Affine.binary at h
    simp only [] at h
    split at h
    · rename_i hit
      rw [fixed hit]
      exact times h
    · split at h
      · rename_i hit
        rw [fixed hit,times h]; exact UInt64.mul_comm ..
      · contradiction
  case shr =>
    unfold C.Views.Affine.binary at h
    simp only [] at h
    split at h
    · rename_i hit
      cases h
      rw [hit.1,column,fixed hit.2]
      have bound : (b.offset.toUInt64 % 64).toNat < 64 := by simp;omega
      simp only [denotes,natural,col,sourceAt,Option.none_bind,Option.getD_none,UInt64.toNat_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one]
      change _ = i >>> (b.offset.toUInt64 % 64)
      rw [←(@UInt64.ofNat_toNat (i >>> (b.offset.toUInt64 % 64))),UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt bound]
    · contradiction
  case shl =>
    unfold C.Views.Affine.binary at h
    simp only [] at h
    split at h
    · rename_i hit
      rw [fixed hit,times h,power]
      rfl
    · contradiction

end ViveProofs.Renderer.Views.Affine
