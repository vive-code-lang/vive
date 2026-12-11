-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.Loops.Lanes

open IR (Bin)

inductive Combine where
  | add | mul | xor | bor | band | least | greatest
  deriving BEq, Repr

/-- Associative updates carried by a single binary word operation. -/
def Combine.ofBin? : Bin → Option Combine
  | .add => some .add
  | .xor => some .xor
  | .bor => some .bor
  | .band => some .band
  | _ => none

/-- Subtraction scans the additive inverses at the width of the cell.
    A packed product keeps that width throughout its shuffle network. -/
def Combine.forScan? : Bin → Option Combine
  | .sub => some .add
  | .mul => some .mul
  | op => Combine.ofBin? op

/-- Extrema use a comparison and selection in the checked program. -/
@[inline] def Combine.apply (op : Combine) (binary : Bin → α) (less greater : α) : α :=
  match op with
  | .mul => binary .mul
  | .add => binary .add | .xor => binary .xor | .bor => binary .bor | .band => binary .band
  | .least => less
  | .greatest => greater

def Combine.eval (op : Combine) (a b : UInt64) :=
  op.apply (fun bin => bin.eval a b) (if a < b then a else b) (if a < b then b else a)

def Combine.identity : Combine → UInt64
  | .mul => 1
  | .band | .least => ~~~0
  | _ => 0

def Combine.packsFlags : Combine → Bool
  | .add | .xor | .bor => true
  | .mul | .band | .least | .greatest => false

def Combine.isBitwise : Combine → Bool
  | .xor | .bor | .band => true
  | _ => false

/-- Word operations whose low 32 bits agree with a packed prefix step. -/
def prefixBinary (op : Bin) (x y : Nat) : Bool :=
  match op with
  | .add | .sub | .mul | .band | .bor | .xor => true
  | .shl => decide (y < 32)
  | .shr => decide (x < UInt32.size ∧ y < 32)
  | _ => false

end Vive.Core.Loops.Lanes
