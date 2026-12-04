-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Packets
import Vive.Core.Reference.Library.UTF8.ASCII

/-! A packed ASCII stride advances at least one byte. The upper bound
    is the remaining room because the selected count is clipped there. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
namespace Stride
open Core.IR Core.Reference.Library

private theorem shiftHigh (x : UInt64) : (Bin.shr.eval x 56).toNat = x.toNat/2^56 := by
  simp [Bin.eval,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]

private theorem positive (x : UInt64) (h : (Bin.shr.eval x 56).toNat < 128) :
    0 < (Bin.shr.eval (BitEnd.high.count (Bin.band.eval x 9259542123273814144)) 3).toNat := by
  rw [shiftHigh,←Bytes.Lanes.top] at h
  have ascii : UTF8.ascii (UTF8.head (Bytes.Lanes.bytes x)) := h
  have yes := UTF8.ASCII.nonzero ascii
  change 0 < (BitEnd.high.count (x &&& 9259542123273814144)).toNat / 8 at yes
  simpa [Bin.eval,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow] using yes

def minimum (a b : Term) := Term.choose ⟨.less,a,b⟩ a b

theorem min_eval (a b : Term) :
    ((minimum a b).eval v).toNat = min (a.eval v).toNat (b.eval v).toNat := by
  rw [minimum,Term.eval_choose]
  split <;> rename_i h <;> unfold Test.holds WordRelation.holds at h <;> simp only at h <;> omega

def top (bits : Term) := Term.bin .shr bits (.lit 56)

def packed (bits : Term) := Term.bin .shr (.count .high (.bin .band bits (.lit 9259542123273814144))) (.lit 3)

theorem clipped (h : 0 < (left.eval v).toNat)
    (head : (Test.mk .less (top bits) (.lit 128)).holds v) :
    0 < ((minimum left (packed bits)).eval v).toNat ∧ ((minimum left (packed bits)).eval v).toNat ≤ (left.eval v).toNat := by
  have yes : 0 < ((packed bits).eval v).toNat := positive (bits.eval v) head
  rw [min_eval]
  omega

end Stride

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
