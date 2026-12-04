-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Capacity
import ViveProofs.Renderer.Views.Ordinal.Operands
import ViveProofs.Renderer.Views.Preheader.Admission
import ViveProofs.Renderer.Views.Preheader.Capacity

/-! A quotient guard describes a mathematical span whose width
    includes a possible trailing offset. The admitted inline lap
    count visits every index below the checked bound. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Vive
open C.Views (Capacity)
open Optimizer.Elision (Form)

theorem strided (cap : Capacity.Test) (lo hi count extent : UInt64) (size : count.toNat = hi.toNat-lo.toNat)
    (enough : hi.toNat*cap.stride.toNat+cap.start ≤ extent.toNat) : (trailing cap).fits lo.toNat count.toNat extent.toNat := by
  by_cases zero : count.toNat = 0
  · simp [Loops.Span.fits,zero]
  have sum_ : hi.toNat = lo.toNat+(count.toNat-1)+1 := by omega
  rw [sum_,Nat.add_mul,Nat.add_mul,Nat.one_mul] at enough
  have index (i : Nat) : (trailing cap).index lo.toNat i = ((lo.toNat*cap.stride.toNat + i*cap.stride.toNat : Nat) : Int) := by
    simp only [Loops.Span.index,trailing,Int.add_zero,Int.natCast_add,Int.natCast_mul]
    rw [Int.mul_comm (↑cap.stride.toNat) (↑lo.toNat),Int.mul_comm (↑cap.stride.toNat) (↑i)]
  have bound : extent.toNat < UInt64.size := UInt64.toNat_lt _
  simp only [Loops.Span.fits,index,beq_eq_false_iff_ne.mpr zero,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,bound,true_and]
  change _ ∧ _ + ↑(cap.start + cap.stride.toNat) ≤ (extent.toNat:Int)
  simp only [Nat.zero_mul,Nat.add_zero]
  omega

end ViveProofs.Renderer.Views.Ordinal
