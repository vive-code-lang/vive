-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# The standard binary64 to unsigned integer decision tree

After the zero and subunit cases, a comparison of the input bits
selects positive normal inputs below 2⁶⁴. The leading bit is aligned
at bit 63 for a single right shift. Keep both checked guards,
even for truncation where the rounding increment is zero.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core Reference
open IEEE (Precision Raw)
open Lexical (Term Test)

def increment (up : Bool) : UInt64 := if up then 1 else 0

def emit (x : Term) := Tree.accept (.word x)

def require (check : Cmp) (x y : Term) (rest : Tree) := Tree.branch (Test.ofCmp check x y) rest .reject

def exponent (x : Term) : Term := .bin .shr x (.lit 52)

def rightShift (x : Term) : Term := .bin .sub (.lit 1086) (exponent x)

def aligned (x : Term) : Term :=
  .bin .bor (.bin .shl x (.bin .sub (.lit 63) (.lit 52))) (.lit 0x8000000000000000)

def normalized (up : Bool) (x : Term) : Tree :=
  let m := aligned x
  let shift := rightShift x
  let offset := Term.lit (increment up)
  let base := Term.bin .shr (.bin .sub m offset) shift
  let result := Term.bin .add base offset
  require .le offset m <| require .le base result <| emit result

def unsigned (up : Bool) : Schema :=
  let x := Term.input 0
  let zero := emit (.lit 0)
  let one := Term.lit 0x3ff0000000000000
  let small := Tree.branch (Test.ofCmp .eq x (.lit 0)) zero (emit (.lit (increment up)))
  let negative := require .lt (.bin .xor x (.lit 0x8000000000000000)) one zero
  let large := Tree.branch (Test.ofCmp .lt x (.lit 0x43f0000000000000)) (normalized up x) negative
  ⟨.fp .binary64, .word, .branch (Test.ofCmp .lt x one) small large⟩

end Vive.Compiler.Correspondence.Conversion
