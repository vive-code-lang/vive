-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Model

/-! A fitted traversal moves its cursor without wrap. These
    identities relate the residual worker positions to each byte
    requested by the single ordered helper call. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Copying.Ordered (Region)
variable {j : Job} {i k : Nat} {start : UInt64}

theorem pos (fit : j.fits start) (h : i ≤ j.laps.toNat) :
    (j.pos start i).toNat = if j.down then start.toNat-i else start.toNat+i := by
  have top := j.view.len.toNat_lt
  have eq : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (show i < 2^64 by have := j.laps.toNat_lt; omega)
  unfold Job.fits at fit
  unfold Job.pos
  split <;> rename_i dir
  · rw [if_pos dir] at fit
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),eq]
  · rw [if_neg dir] at fit
    rw [UInt64.toNat_add,eq,Nat.mod_eq_of_lt (by omega)]

theorem next (j : Job) (x : UInt64) (i : Nat) :
    j.pos x (i+1) = if j.down then j.pos x i - 1 else j.pos x i + 1 := by
  unfold Job.pos
  rw [show (i+1).toUInt64 = i.toUInt64+1 from UInt64.ofNat_add ..]
  split <;> simp only [UInt64.sub_eq_add_mul,UInt64.mul_add,UInt64.add_assoc]

theorem address (fit : j.fits start) (h : i < j.laps.toNat) :
    (j.address start i).toNat = if j.down then start.toNat-i-1 else start.toNat+i := by
  rw [Job.address,pos fit (by split <;> omega)]
  split <;> omega

theorem within (fit : j.fits start) (h : i < j.laps.toNat) : (j.address start i).toNat < j.view.len.toNat := by
  rw [address fit h]
  unfold Job.fits at fit
  split at fit <;> rename_i dir <;> simp [dir] <;> omega

theorem span (fit : j.fits start) (h : k ≤ j.laps.toNat) : j.low start k + k ≤ j.view.len.toNat := by
  unfold Job.low Job.fits at *
  split at fit <;> rename_i dir <;> simp [dir] <;> omega

theorem part (fit : j.fits start) (lim : k ≤ j.laps.toNat) (h : i < k) :
    (j.region base k).part (base+j.low start k) i 1 = base + (j.address start i).toNat := by
  rw [address fit (by omega)]
  unfold Job.fits at fit
  split at fit <;> rename_i dir <;> simp [dir,Region.part,Job.region,Job.low] <;> omega

theorem lessLeft (h : i ≤ j.laps.toNat) : (j.laps - i.toUInt64).toNat = j.laps.toNat - i := by
  have eq : i.toUInt64.toNat = i := UInt64.toNat_ofNat_of_lt' (show i < 2^64 by have := j.laps.toNat_lt; omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),eq]

end ViveProofs.Renderer.Views.Relocate
