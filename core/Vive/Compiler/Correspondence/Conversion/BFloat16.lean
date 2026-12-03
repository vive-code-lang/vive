-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-!
# Expected symbolic values for word-carried bfloat16 conversions

Widening masks the low halfword and shifts the result into the
high half of a binary32 encoding. The canonical form selects
0x7fc00000 for either sign of NaN. Narrowing adds the rounding
bias and the parity bit in the low word before extracting the
high sixteen bits. The NaN selection uses the original magnitude.
-/

namespace Vive.Compiler.Correspondence.Conversion

open Core
open Lexical (Term Test)

namespace BFloat16

def chooseNaN (mask infinity canonical : UInt64) (x result : Term) :=
  Term.choose (Test.ofCmp .lt (.lit infinity) (.bin .band x (.lit mask))) (.lit canonical) result

def lift (x : Term) := Term.bin .shl (.bin .band x (.lit 0xffff)) (.lit 16)

def widened (canonical : Bool) (input : Term) :=
  if canonical then chooseNaN 0x7fff 0x7f80 0x7fc00000 input (lift input) else lift input

def odd (x : Term) := Term.bin .shr (.bin .band x (.lit 0x10000)) (.lit 16)

def biased (x : Term) := Term.bin .band (.bin .add (.bin .add x (.lit 0x7fff)) (odd x)) (.lit 0xffffffff)

def narrowed (x : Term) :=
  Term.bin .shr (chooseNaN 0x7fffffff 0x7f800000 0x7fc00000 x (biased x)) (.lit 16)

def widen (canonical : Bool) : Schema := ⟨.word, .word, .accept (.word (widened canonical (.input 0)))⟩

def narrow : Schema := ⟨.word, .word, .accept (.word (narrowed (.input 0)))⟩

end BFloat16

end Vive.Compiler.Correspondence.Conversion
