-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core.WordNarrow

/-- A logical right shift then sees no discarded high bits and its effective
    count is valid for a 32-bit C operand. -/
def fitsShift32 (source count : Nat) : Bool :=
  source < UInt32.size && count < 32

inductive Shift where
  | word32 (amount : Nat)
  | zero

def shift? (slots : List Nat) (i : Nat) (k : UInt64) : Option Shift :=
  if slots.contains i then
    let n := k.toNat % 64
    some (if n < 32 then .word32 n else .zero)
  else none

end Vive.Core.WordNarrow
