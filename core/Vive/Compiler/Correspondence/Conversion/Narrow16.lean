-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Binary16

/-!
# The selected binary32 and binary64 to binary16 word conversions

The decision tree captures the parameters substituted into the
library family, including the selected NaN policy. The tree checks
the two endpoints and the smallest normal. Each interior rounding
leaf adds the bias and retained parity before shifting. The tiny
leaf restores the leading one and computes the scale required for
a grid of 2⁻²⁴. Both paths use the original fraction.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Lexical (Term Test)
open Vive.IEEE (Precision)

namespace Binary16

namespace Narrow

def width (p : Precision) := Term.lit p.width.toUInt64
def fraction (p : Precision) := Term.lit p.fractionBits.toUInt64
def bias (p : Precision) := Term.lit p.bias.toNat.toUInt64
def weight (k : Term) := Term.bin .shl (.lit 1) k
def previous (k : Term) := Term.bin .sub k (.lit 1)
def head (p : Precision) (e : Term) := Term.bin .shl e (fraction p)

def sign (p : Precision) (x : Term) :=
  Term.bin .band (.bin .shr x (.bin .sub (width p) (.lit 16))) (.lit 0x8000)

def magnitude (p : Precision) (x : Term) :=
  Term.bin .band x (previous (weight (previous (width p))))

def shift (p : Precision) := Term.bin .sub (fraction p) (.lit 10)
def middle (k : Term) := weight (previous k)
def inf (s : Term) := Term.bin .bor s (.lit 0x7c00)
def infinite (p : Precision) := head p (.bin .add (.bin .mul (.lit 2) (bias p)) (.lit 1))
def overflow (p : Precision) := Term.bin .sub (head p (.bin .add (bias p) (.lit 16))) (middle (shift p))
def offset (p : Precision) (n : UInt64) := head p (.bin .sub (bias p) (.lit n))

def payload (p : Precision) (m : Term) := Term.bin .band (.bin .shr m (shift p)) (.lit 0x3ff)

def rawNaN (p : Precision) (s m : Term) :=
  let f := payload p m
  let val := Term.choose (Test.ofCmp .lt f (.lit 1)) (.lit 1) f
  Term.bin .bor (inf s) val

def rounded (n parity k : Term) :=
  let odd := Term.bin .band (.bin .shr parity k) (.lit 1)
  let adjusted := previous (.bin .add n (middle k))
  Term.bin .shr (.bin .add adjusted odd) k

def normal (p : Precision) (m : Term) := rounded (.bin .sub m (offset p 15)) m (shift p)

def gap (p : Precision) (m : Term) :=
  let base := Term.bin .sub (.bin .add (bias p) (fraction p)) (.lit 24)
  Term.bin .sub base (.bin .shr m (fraction p))

def significand (p : Precision) (m : Term) :=
  let unit := weight (fraction p)
  Term.bin .bor (.bin .band m (previous unit)) unit

def tiny (p : Precision) (m : Term) :=
  let sig := significand p m
  rounded sig sig (gap p m)

def result (x : Term) := Tree.accept (.word x)

def policy (p : Precision) (raw : Bool) (s m : Term) : Tree :=
  .branch (Test.ofCmp .eq (.lit (if raw then 1 else 0)) (.lit 1))
    (result (rawNaN p s m)) (result (.lit 0x7e00))

def stages (p : Precision) (raw : Bool) (s m : Term) : Tree :=
  .branch (Test.ofCmp .lt (infinite p) m) (policy p raw s m) <|
    .branch (Test.ofCmp .le (overflow p) m) (result (inf s)) <|
      .branch (Test.ofCmp .le m (offset p 25)) (result s) <|
        .branch (Test.ofCmp .le (offset p 14) m)
          (result (.bin .bor s (normal p m))) (result (.bin .bor s (tiny p m)))

end Narrow

def narrow (p : Precision) (raw : Bool) : Schema :=
  let x := Term.input 0
  ⟨.word, .word, Narrow.stages p raw (Narrow.sign p x) (Narrow.magnitude p x)⟩

end Binary16

end Vive.Compiler.Correspondence.Conversion
