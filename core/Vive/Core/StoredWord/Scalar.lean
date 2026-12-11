-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

/-! Unsigned bounds shared by frame, expression and loop analyses. -/
namespace Vive.Core.StoredWord
open IR

abbrev Bounds := Array Nat

def wordMax : Nat := 0xffffffffffffffff

/-- Positive entries store the exclusive upper bound. Zero represents the
    whole word space, so unknown slots stay immediate values in the solver. -/
def encode (cap : Nat) := if cap < wordMax then cap+1 else 0
def decode : Nat → Nat
  | 0 => wordMax
  | n+1 => n

def width (n : Nat) := if n = 0 then 0 else n.log2 + 1

def argBound (facts : Bounds) : Arg → Nat
  | .lit k => k.toNat
  | .reg i => decode (facts[i]?.getD 0)

/-- The common scalar transfer takes inclusive bounds and any exact operands.
    Frame, lane and call analyses keep their own representations. -/
def binaryUpper (fn : Bin) (left right : Option UInt64) (x y : Nat) : Nat :=
  match fn with
  | .band => min x y
  | .bor | .xor =>
    -- Once the high bit is reachable the containing mask is the whole word.
    let hi := max x y
    if hi ≥ 2^63 then wordMax else (1 <<< width hi) - 1
  | .add => min wordMax (x + y)
  | .mul => min wordMax (x * y)
  | .mulHi => x * y / 2^64
  | .sub => match left with
    | some k => if y ≤ k.toNat then x else wordMax
    | none => wordMax
  | .shl => match right with
    | some k => min wordMax (x <<< (k.toNat % 64))
    | none => wordMax
  | .shr => match right with
    | some k => x >>> (k.toNat % 64)
    | none => x
  | .order => 2
  | _ => wordMax

/-- The two result arms are the operands of an unsigned minimum. Exchanging
    only those arms recognizes the corresponding maximum. -/
def selectsMin (cmp : Cmp) (x y yes no : Arg) : Bool :=
  match cmp with
  | .lt | .le => yes == x && no == y
  | _ => false

/-- Widen at backedges so an unknown counter cannot grow one unit per lap. -/
def loopBound (cap : Nat) : Nat :=
  if cap = 0 then 0 else if cap ≤ 1 then 1 else if cap ≤ 3 then 3
  else if cap ≤ 7 then 7 else if cap ≤ 15 then 15 else if cap ≤ 0xff then 0xff
  else if cap ≤ 0xffff then 0xffff else if cap ≤ 0xffffff then 0xffffff
  else if cap ≤ 0xffffffff then 0xffffffff else if cap ≤ 0xffffffffffff then 0xffffffffffff
  else wordMax

def minimum : Arg → UInt64
  | .lit n => n | .reg _ => 0

def ceiling (cap : Nat) : UInt64 := (min cap wordMax).toUInt64

end Vive.Core.StoredWord
