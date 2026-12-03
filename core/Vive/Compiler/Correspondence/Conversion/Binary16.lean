-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Decision trees for binary16 widening

The magnitude selects zero, a subnormal, a special encoding or
a normal. Each leaf reattaches the sign, and the caller can apply
a quieting or canonicalizing NaN selection. A leading-zero count
determines the normalization shift on the subnormal path.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Lexical (Term Test)

namespace Binary16

inductive Policy where
  | raw
  | quiet
  | canonical
  deriving DecidableEq, Repr

def magnitude (x : Term) := Term.bin .band x (.lit 0x7fff)
def sign (x : Term) := Term.bin .shl (.bin .band x (.lit 0x8000)) (.lit 16)

def adjust (mode : Policy) (m y : Term) : Term :=
  let nan := Test.ofCmp .lt (.lit 0x7c00) m
  match mode with
  | .raw => y
  | .quiet => Term.choose nan (.bin .bor y (.lit 0x400000)) y
  | .canonical => Term.choose nan (.lit 0x7fc00000) y

def align (m : Term) := Term.bin .sub (.count .high m) (.lit 53)

def tiny (s m : Term) :=
  let k := align m
  let e := Term.bin .shl (.bin .sub (.lit 112) k) (.lit 23)
  let f := Term.bin .shl m (.bin .add k (.lit 13))
  Term.bin .bor s (.bin .add e f)

def special (s m : Term) :=
  let f := Term.bin .shl (.bin .band m (.lit 0x3ff)) (.lit 13)
  Term.bin .bor (.bin .bor s (.lit 0x7f800000)) f

def normal (s m : Term) := Term.bin .bor s (.bin .add (.bin .shl m (.lit 13)) (.lit 0x38000000))

def widths (mode : Policy) (s m : Term) : Tree :=
  let result := fun y => Tree.accept (.word (adjust mode m y))
  .branch (Test.ofCmp .eq m (.lit 0)) (result s) <|
    .branch (Test.ofCmp .lt m (.lit 0x400)) (result (tiny s m)) <|
      .branch (Test.ofCmp .le (.lit 0x7c00) m) (result (special s m)) (result (normal s m))

def widen (mode : Policy) : Schema := ⟨.word, .word, widths mode (sign (.input 0)) (magnitude (.input 0))⟩

end Binary16

end Vive.Compiler.Correspondence.Conversion
