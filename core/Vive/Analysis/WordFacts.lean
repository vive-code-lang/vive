-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.FrameJoin
import Vive.Core.IR.Word

namespace Vive.Analysis.WordFacts

open Vive.Core.IR

abbrev Facts := Array (Option UInt64)

def meet (a b : Facts) : Facts :=
  FrameJoin.zipWith (fun x y => if x == y then x else none)
    (fun old y => if y.isSome && old () != y then some none else none)
    (by intro x y; cases y <;> simp <;> split <;> simp_all) a b

def substArg (facts : Facts) : Arg → Arg
  | .reg i => (facts[i]?.join).elim (.reg i) .lit
  | a => a

def foldBin (f : Bin) : Arg → Arg → Option Arg
  | .lit a, .lit b => some (.lit (f.eval a b))
  | .reg i, .reg j =>
    if i != j then none else match f with
    | .sub | .xor => some (.lit 0)
    | .band | .bor => some (.reg i)
    | _ => none
  | .reg i, .lit n => match f with
    | .add | .sub | .xor | .bor => if n == 0 then some (.reg i) else none
    | .mul => if n == 0 then some (.lit 0) else if n == 1 then some (.reg i) else none
    | .band => if n == 0 then some (.lit 0) else none
    | .shl | .shr => if n % 64 == 0 then some (.reg i) else none
    | .mulHi | .order | .ashr _ | .lanes .. => none
  | .lit n, .reg i => match f with
    | .add | .xor | .bor => if n == 0 then some (.reg i) else none
    | .mul => if n == 0 then some (.lit 0) else if n == 1 then some (.reg i) else none
    | .band => if n == 0 then some (.lit 0) else none
    | _ => none

def foldCmp (c : Cmp) : Arg → Arg → Option Bool
  | .lit x, .lit y => some (c.eval x y)
  | .reg i, .reg j => if i == j then some (c.eval 0 0) else none
  | .reg _, .lit n => match c with
    | .lt => if n == 0 then some false else none
    | _ => none
  | .lit n, .reg _ => match c with
    | .le => if n == 0 then some true else none
    | _ => none

/-- A successful equality test fixes an unknown register when its other
operand is literal. This is useful for dispatch on integer tags. -/
def onEqual (s : Facts) : Arg → Arg → Facts
  | .reg i, .lit n | .lit n, .reg i => s.setIfInBounds i (some n)
  | _, _ => s

end Vive.Analysis.WordFacts
