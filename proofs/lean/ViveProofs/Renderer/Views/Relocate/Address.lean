-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Link
import ViveProofs.Renderer.Views.Relocate.Slots

/-! The C helper receives the low address even on a descending
    traversal. The count covers either the full trip or its prefix. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Counted (operand constant)
open Renderer.Workers (WordVal)
open C.Copying.Ordered (Arguments)
variable {get : C.Scalar.Lookup} {n x : UInt64} {j : Job} {k : Nat}

def index (down : Bool) (start n : UInt64) :=
  if down then (start - 1) - (n - 1) * 1 else start

def supplied (j : Job) (b : Bases) (n : UInt64) : Arguments :=
  let addr := fun s => j.view.address b + index j.down s n
  ⟨addr j.src,addr j.dst,n*1,1,j.down⟩

private theorem one : Eval get (.literal .int 1) .int 1 := rfl

theorem offset_value (a : WordVal get (operand place) x) (count : WordVal get (operand (.name var)) n) :
    WordVal get (C.Views.Relocate.offset down place var) (index down x n) := by
  cases down
  · exact a
  · have left := (eval_binary .sub a (show WordVal get (constant 1) 1 from eval_literal (word_range 1))).trans (Words.sub x 1)
    have gap := (eval_binary .sub count one).trans (Words.sub n 1)
    have bytes := (eval_binary .mul gap one).trans (Words.mul (n-1) 1)
    exact (eval_binary .sub left bytes).trans (Words.sub (x-1) ((n-1)*1))

private theorem offset_exact (room : j.fits x) (positive : 0 < k) (space : k ≤ j.laps.toNat) :
    index j.down x k.toUInt64 = (j.low x k).toUInt64 := by
  unfold index Job.low
  split <;> rename_i down
  · have fit : k ≤ x.toNat := by simp [Job.fits,down] at room; omega
    have stop := x.toNat_lt
    have kv : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt' (show k < 2^64 by omega)
    have npos : (1:UInt64) ≤ k.toUInt64 := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega)
    have xpos : (1:UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega)
    have pre : k.toUInt64-1 ≤ x-1 := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_sub_of_le _ _ npos,UInt64.toNat_sub_of_le _ _ xpos,kv]
      omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.mul_one,UInt64.toNat_sub_of_le _ _ pre,UInt64.toNat_sub_of_le _ _ npos,
      UInt64.toNat_sub_of_le _ _ xpos,kv,UInt64.toNat_ofNat_of_lt' (show x.toNat-k < 2^64 by omega)]
    change x.toNat-1-(k-1)=_
    omega
  · simp

theorem skipWord (positive : 1 < j.laps.toNat) : j.laps - 1 = j.skip.toUInt64 := by
  have small : (1:UInt64) ≤ j.laps := UInt64.le_iff_toNat_le.mpr (by change 1 ≤ _; omega)
  apply UInt64.toNat_inj.mp
  unfold Job.skip
  rw [UInt64.toNat_sub_of_le _ _ small, UInt64.toNat_ofNat_of_lt' (show j.laps.toNat-1 < 2^64 by have := j.laps.toNat_lt; omega)]
  rfl

theorem supplied_eq (room : Room j) (pos : 0 < k) (fit : k ≤ j.laps.toNat) :
    supplied j b k.toUInt64 = arguments j b k := by
  simp only [supplied,arguments,UInt64.mul_one,offset_exact room.src pos fit,offset_exact room.dst pos fit]

theorem tailAddress (room : Room j) (positive : 0 < j.laps.toNat) :
    j.low j.dst j.laps.toNat + (if j.down then 0 else j.laps.toNat-1) =
      (j.address j.dst j.skip).toNat := by
  rw [address room.dst (by unfold Job.skip; omega)]
  unfold Job.low Job.skip
  split <;> omega

end ViveProofs.Renderer.Views.Relocate
