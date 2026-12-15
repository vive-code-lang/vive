-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.LinearByteFold

/-- An affine Boolean function of the 32 incoming state bits and eight input
    byte bits. Bit 40 is the constant term. Each word bit has its own form. -/
abbrev Form := UInt64
abbrev Formula := Array Form

namespace Formula

def one : Form := (1 : UInt64) <<< 40

def literal (n : UInt64) : Formula :=
  (Array.range 64).map fun i => if n &&& ((1 : UInt64) <<< i.toUInt64) != 0 then one else 0

def input (first width : Nat) : Formula :=
  (Array.range 64).map fun i => if i < width then 1 <<< (first+i).toUInt64 else 0

def upper (a : Formula) : UInt64 :=
  a.foldr (fun f n => (n <<< 1) ||| (if f == 0 then 0 else 1)) 0

/-- Multiplication of two forms is affine if a factor is constant, or
    their linear parts agree (x*x=x and x*(1+x)=0). -/
@[inline] def product? (a b : Form) : Option Form :=
  if a == 0 || b == 0 then some 0
  else if a == one then some b else if b == one || a == b then some a
  else if a ^^^ b == one then some 0 else none

@[inline] private def zip? (f : Form → Form → Option Form) (a b : Formula) :=
  (Array.range 64).mapM fun i => f a[i]! b[i]!

def select? (test : Form) (yes no : Formula) : Option Formula :=
  zip? (fun a b => return b ^^^ (← product? test (a ^^^ b))) yes no

def xor (a b : Formula) := a.zipWith (· ^^^ ·) b

def binary? (f : IR.Bin) (a b : Formula) (count : Option UInt64) : Option Formula := do
  match f with
  | .xor => return xor a b
  | .band => zip? product? a b
  | .bor => zip? (fun x y => return x ^^^ y ^^^ (← product? x y)) a b
  | .shr | .shl =>
    let shift := (← count).toNat % 64
    return (Array.range 64).map fun i =>
      if f matches .shr then a[i+shift]?.getD 0
      else if i < shift then 0 else a[i-shift]!
  | _ => none

/-- Comparing two words for equality is affine when every nonconstant bit
    tests the same predicate. Opposite requirements make the test false. -/
def equal? (a b : Formula) : Option Form :=
  (min a.size b.size).foldM (fun i h test => product? test (one ^^^ (a[i] ^^^ b[i]))) one

/-- Derive the byte lookup only if every output bit is exactly the corresponding
    bit of (state >> 8) XOR table[lowByte(state) XOR byte]. No sampling. -/
def table? (a : Formula) : Option (Array UInt64) := do
  guard ((a.extract 32 64).all (· == 0))
  let mut columns := Array.replicate 8 (0 : UInt64)
  for bit in [:32] do
    let carry : UInt64 := if bit+8 < 32 then 1 <<< (bit+8).toUInt64 else 0
    let rest := a[bit]! ^^^ carry
    let low := rest &&& 255
    guard (rest == (low ||| (low <<< 32)))
    for i in [:8] do
      if low &&& (1 <<< i.toUInt64) != 0 then
        columns := columns.modify i (· ||| (1 <<< bit.toUInt64))
  let mut words := #[0]
  for col in columns do words := words ++ words.map (· ^^^ col)
  return words

end Formula
end Vive.Core.LinearByteFold
