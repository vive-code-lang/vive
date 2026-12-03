-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# The standard binary64 to unsigned integer decision tree

The source bit comparisons select negative values, zero, positive
values below one, and the interval from one through the predecessor
of 2⁶⁴. In the latter interval the symbolic expressions split at
the exponent of 2⁵². Each tree retains the compiler's overflow
guards for the checked subtraction, shift and final increment.
The Boolean parameter selects ceiling or truncation.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core Reference
open IEEE (Precision Raw)
open Lexical (Term Test)

def increment (up : Bool) : UInt64 := if up then 1 else 0

def emit (x : Term) := Tree.accept (.word x)

def require (check : Cmp) (x y : Term) (rest : Tree) := Tree.branch (Test.ofCmp check x y) rest .reject

def integral (e m : Term) : Tree :=
  let shift := Term.bin .sub e (.lit 1075)
  let bound := Term.bin .shr (.lit 0xffffffffffffffff) shift
  require .le (.lit 1075) e <| require .le shift (.lit 63) <| require .le m bound <| emit (.bin .shl m shift)

def fractional (offset e m : Term) : Tree :=
  let shift := Term.bin .sub (.lit 1075) e
  let base := Term.bin .shr (.bin .sub m offset) shift
  let result := Term.bin .add base offset
  require .le offset m <| require .le e (.lit 1075) <| require .le shift (.lit 63) <|
    require .le base result <| emit result

def exponent (x : Term) : Term := .bin .shr x (.lit 52)

def significand (x : Term) : Term := .bin .bor (.bin .band x (.lit 0xfffffffffffff)) (.lit 0x10000000000000)

def normalized (up : Bool) (x : Term) : Tree :=
  let e := exponent x
  let m := significand x
  .branch (Test.ofCmp .le (.lit 1075) e) (integral e m) (fractional (.lit (increment up)) e m)

def unsigned (up : Bool) : Schema :=
  let x := Term.input 0
  let zero := emit (.lit 0)
  let negative := require .lt x (.lit 0xbff0000000000000) zero
  let nonnegative := Tree.branch (Test.ofCmp .eq x (.lit 0)) zero <|
    .branch (Test.ofCmp .lt x (.lit 0x3ff0000000000000)) (emit (.lit (increment up))) <|
      require .lt x (.lit 0x43f0000000000000) (normalized up x)
  ⟨.fp .binary64, .word, .branch (Test.ofCmp .le (.lit 0x8000000000000000) x) negative nonnegative⟩

end Vive.Compiler.Correspondence.Conversion
