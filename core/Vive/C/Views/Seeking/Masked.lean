-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! A masked scan tries whole groups and then individual bytes.
    A nonzero group difference leaves the cursor unchanged. -/
namespace Vive.C.Views.Seeking.Masked

def fill (x : BitVec 8) : (n : Nat) → BitVec (8*n)
  | 0 => 0
  | n+1 => fill x n ++ x

def pack (big : Bool) (read : Nat → Option UInt8) (i : Nat) : (n : Nat) → Option (BitVec (8*n))
  | 0 => some 0
  | n+1 => do
    let x ← read (i + if big then n else 0)
    return (← pack big read (i + if big then 0 else 1) n) ++ x.toBitVec

def difference (big : Bool) (bits value : BitVec 8) (read : Nat → Option UInt8) (i : Nat) : Nat → Option (BitVec 64)
  | 0 => some 0
  | n+1 => do
    let word ← pack big read i 8
    let rest ← difference big bits value read (i+8) n
    return ((word &&& fill bits 8) ^^^ fill value 8) ||| rest

def groups (big : Bool) (bits value : BitVec 8) (read : Nat → Option UInt8) (words i : Nat) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    if (← difference big bits value read i words) != 0 then return 0
    return 8*words + (← groups big bits value read words (i+8*words) n)

end Vive.C.Views.Seeking.Masked
