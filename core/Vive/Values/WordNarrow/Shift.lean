-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Values.WordNarrow

inductive Shift where
  | word32 (amount : Nat)
  | zero

def shift? (slots : List Nat) (i : Nat) (k : UInt64) : Option Shift :=
  if slots.contains i then
    let n := k.toNat % 64
    some (if n < 32 then .word32 n else .zero)
  else none

end Vive.Values.WordNarrow
